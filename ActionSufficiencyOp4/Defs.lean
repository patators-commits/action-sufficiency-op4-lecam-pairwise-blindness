module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace ActionSufficiency.OP4

noncomputable section

abbrev PairSample (D : ℕ) := Fin D → Bool × Bool
abbrev Dataset (m D : ℕ) := Fin m → PairSample D

def bSign (b : Bool) : ℝ := if b then 1 else -1

/-- Single-axis pair law with uniform marginals `1/4 * (1 + δ * bSign u * bSign v)` on active axis `j`
and independent `(1/4)` fair-coin pairs on all `D - 1` noise axes (`|δ| ≤ 1`). -/
def pairProb {D : ℕ} (δ : ℝ) (j : Fin D) (x : PairSample D) : ℝ :=
  ∏ i : Fin D, if i = j then (1 + δ * bSign (x i).1 * bSign (x i).2) / 4 else (1 : ℝ) / 4

def nullPairProb {D : ℕ} (_x : PairSample D) : ℝ :=
  ∏ _i : Fin D, (1 : ℝ) / 4

def datasetProb {m D : ℕ} (δ : ℝ) (j : Fin D) (ω : Dataset m D) : ℝ :=
  ∏ t : Fin m, pairProb δ j (ω t)

def nullDatasetProb {m D : ℕ} (ω : Dataset m D) : ℝ :=
  ∏ t : Fin m, nullPairProb (ω t)

end

end ActionSufficiency.OP4
