module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Single-Probe Marginal Blindness and Multi-Axis Le Cam Chi-Square Minimax Sample-Complexity Bound (`ActionSufficiency.OP4`)

Standalone formal verification surface establishing:
1. **`ActionSufficiency.OP4.single_probe_marginal_blindness`**: single-coordinate probes of the
   correlated pair experiment `pairProb δ j` collapse identically onto the uniform `(1/2)^D`
   distribution for every hidden axis `j ∈ Fin D` and correlation `δ`.
2. **`ActionSufficiency.OP4.lecam_minimax_multiple_axis_sample_bound`**: across `D ≥ 1` candidate
   axes and `m` iid pair observations (`|δ| ≤ 1`), every randomized decision rule `ψ : Dataset m D → ℝ`
   (`0 ≤ ψ ≤ 1`) with false-alarm rate `≤ α` under `nullDatasetProb` and worst-case missed-detection
   rate `≤ β` satisfies `(D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1`.
-/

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

namespace ActionSufficiency.OP4

noncomputable section

/-- **1. Exact Single-Probe Marginal Blindness (`D_KL = 0`)**: projecting out the second coordinate of
every pair collapses `pairProb δ j` identically onto the uniform `(1/2)^D` law `∏ _i, 1/2` for every
hidden axis `j ∈ Fin D` and every correlation `δ` — single probes carry zero information about `j` or `δ`. -/
theorem single_probe_marginal_blindness {D : ℕ} (δ : ℝ) (j : Fin D) (u : Fin D → Bool) :
    (∑ v : Fin D → Bool, pairProb δ j (fun i => (u i, v i))) = (1 / 2 : ℝ) ^ D := by
  sorry

/-- **2. Exact Orthogonal Chi-Square Mixture Identity & Le Cam Minimax Sample-Complexity Lower Bound**:
for `D ≥ 1`, effective pair contrast `δ = ρ * (1 - 2 * ε) ^ 2` (`|δ| ≤ 1`), and **every** randomized
testing rule `ψ : Dataset m D → ℝ` (`0 ≤ ψ ω ≤ 1`, outputting probability of declaring signal present),
if `ψ` achieves false-alarm rate `≤ α` under `nullDatasetProb` and worst-case missed-detection rate
`≤ β` across all `j ∈ Fin D` (`α + β ≤ 1`), then `(D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1`. -/
theorem lecam_minimax_multiple_axis_sample_bound {m D : ℕ} (hD : 1 ≤ D)
    (δ α β : ℝ) (hδ : |δ| ≤ 1)
    (ψ : Dataset m D → ℝ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1)
    (h_false_alarm : (∑ ω : Dataset m D, nullDatasetProb ω * ψ ω) ≤ α)
    (h_missed : ∀ j : Fin D, (∑ ω : Dataset m D, datasetProb δ j ω * (1 - ψ ω)) ≤ β)
    (h_nontrivial : α + β ≤ 1) :
    (D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1 := by
  sorry

end

end ActionSufficiency.OP4
