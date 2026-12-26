module

public import ActionSufficiencyOp4.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ActionSufficiency.OP4

noncomputable section

namespace Kernel

theorem bSign_true : bSign true = 1 := by simp [bSign]

theorem bSign_false : bSign false = -1 := by simp [bSign]

def q (δ : ℝ) {D : ℕ} (j i : Fin D) (y : Bool × Bool) : ℝ :=
  if i = j then (1 + δ * bSign y.1 * bSign y.2) / 4 else 1 / 4

theorem pairProb_eq {D : ℕ} (δ : ℝ) (j : Fin D) (x : PairSample D) :
    pairProb δ j x = ∏ i : Fin D, q δ j i (x i) := rfl

theorem sum_pi_prod {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    (h : ι → Y → ℝ) : (∑ x : ι → Y, ∏ i, h i (x i)) = ∏ i, ∑ y, h i y := by
  first
    | exact (Fintype.prod_sum h).symm
    | exact (Fintype.prod_sum (f := h)).symm
    | rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_fun_pow {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] (g : Y → ℝ) :
    (∑ x : Fin n → Y, ∏ t, g (x t)) = (∑ y, g y) ^ n := by
  calc (∑ x : Fin n → Y, ∏ t, g (x t)) = ∏ _t : Fin n, ∑ y, g y :=
        sum_pi_prod (fun (_ : Fin n) (y : Y) => g y)
    _ = (∑ y, g y) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem coord_mass (δ : ℝ) {D : ℕ} (j i : Fin D) : ∑ y : Bool × Bool, q δ j i y = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, q, bSign_true, bSign_false]
  by_cases h : i = j
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; norm_num

theorem coord_half (δ : ℝ) {D : ℕ} (j i : Fin D) (a : Bool) :
    ∑ b : Bool, q δ j i (a, b) = 1 / 2 := by
  simp only [Fintype.sum_bool, q, bSign_true, bSign_false]
  by_cases h : i = j
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; norm_num

theorem coord_sq (δ : ℝ) {D : ℕ} (j i : Fin D) :
    ∑ y : Bool × Bool, q δ j i y * q δ j i y = 1 / 4 * (if i = j then 1 + δ ^ 2 else 1) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, q, bSign_true, bSign_false]
  by_cases h : i = j
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; norm_num

theorem coord_ne (δ : ℝ) {D : ℕ} (j k : Fin D) (hjk : j ≠ k) (i : Fin D) :
    ∑ y : Bool × Bool, q δ j i y * q δ k i y = 1 / 4 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, q, bSign_true, bSign_false]
  by_cases h1 : i = j
  · have h2 : ¬i = k := fun h => hjk (h1.symm.trans h)
    simp only [if_pos h1, if_neg h2]; ring
  · by_cases h2 : i = k
    · simp only [if_neg h1, if_pos h2]; ring
    · simp only [if_neg h1, if_neg h2]; norm_num

theorem coord_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) {D : ℕ} (j i : Fin D) (y : Bool × Bool) :
    0 ≤ q δ j i y := by
  obtain ⟨h1, h2⟩ := abs_le.mp hδ
  obtain ⟨a, b⟩ := y
  unfold q
  split_ifs
  · cases a <;> cases b <;> simp only [bSign_true, bSign_false] <;> linarith
  · norm_num

theorem pairProb_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) {D : ℕ} (j : Fin D) (x : PairSample D) :
    0 ≤ pairProb δ j x := by
  rw [pairProb_eq]
  exact Finset.prod_nonneg (fun i _ => coord_nonneg hδ j i (x i))

theorem datasetProb_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) {m D : ℕ} (j : Fin D) (ω : Dataset m D) :
    0 ≤ datasetProb δ j ω :=
  Finset.prod_nonneg (fun t _ => pairProb_nonneg hδ j (ω t))

theorem pair_mass (δ : ℝ) {D : ℕ} (j : Fin D) : ∑ x : PairSample D, pairProb δ j x = 1 := by
  refine (sum_pi_prod (q δ j)).trans ?_
  simp only [coord_mass, Finset.prod_const_one]

theorem pair_null_mass {D : ℕ} : ∑ x : PairSample D, nullPairProb x = 1 := by
  have h4 : ∑ _y : Bool × Bool, (1 : ℝ) / 4 = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  refine (sum_pi_prod (fun (_ : Fin D) (_ : Bool × Bool) => (1 : ℝ) / 4)).trans ?_
  simp only [h4, Finset.prod_const_one]

theorem pair_sq (δ : ℝ) {D : ℕ} (j : Fin D) :
    ∑ x : PairSample D, pairProb δ j x * pairProb δ j x = (1 + δ ^ 2) * (1 / 4 : ℝ) ^ D := by
  simp only [pairProb_eq, ← Finset.prod_mul_distrib]
  refine (sum_pi_prod (fun (i : Fin D) (y : Bool × Bool) => q δ j i y * q δ j i y)).trans ?_
  simp only [coord_sq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  first
    | rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ j)]
    | rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ j)]
    | simp
  first | ring | exact mul_comm _ _

theorem pair_ne (δ : ℝ) {D : ℕ} (j k : Fin D) (hjk : j ≠ k) :
    ∑ x : PairSample D, pairProb δ j x * pairProb δ k x = (1 / 4 : ℝ) ^ D := by
  simp only [pairProb_eq, ← Finset.prod_mul_distrib]
  refine (sum_pi_prod (fun (i : Fin D) (y : Bool × Bool) => q δ j i y * q δ k i y)).trans ?_
  simp only [coord_ne δ j k hjk]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem data_mass {m D : ℕ} (δ : ℝ) (j : Fin D) : ∑ ω : Dataset m D, datasetProb δ j ω = 1 := by
  refine (sum_fun_pow (pairProb δ j)).trans ?_
  rw [pair_mass, one_pow]

theorem null_mass {m D : ℕ} : ∑ ω : Dataset m D, nullDatasetProb ω = 1 := by
  refine (sum_fun_pow (nullPairProb (D := D))).trans ?_
  rw [pair_null_mass, one_pow]

theorem null_eq_c {m D : ℕ} (ω : Dataset m D) : nullDatasetProb ω = ((1 / 4 : ℝ) ^ D) ^ m := by
  simp only [nullDatasetProb, nullPairProb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cmass {m D : ℕ} : ∑ _ω : Dataset m D, ((1 / 4 : ℝ) ^ D) ^ m = 1 := by
  calc ∑ _ω : Dataset m D, ((1 / 4 : ℝ) ^ D) ^ m = ∑ ω : Dataset m D, nullDatasetProb ω :=
        Finset.sum_congr rfl (fun ω _ => (null_eq_c ω).symm)
    _ = 1 := null_mass

theorem data_prod {m D : ℕ} (δ : ℝ) (j k : Fin D) :
    ∑ ω : Dataset m D, datasetProb δ j ω * datasetProb δ k ω =
      (∑ x : PairSample D, pairProb δ j x * pairProb δ k x) ^ m := by
  simp only [datasetProb, ← Finset.prod_mul_distrib]
  exact sum_fun_pow (fun x : PairSample D => pairProb δ j x * pairProb δ k x)

theorem G_ne {m D : ℕ} (δ : ℝ) (j k : Fin D) (hjk : j ≠ k) :
    ∑ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
      (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) = 0 := by
  have e : ∀ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
      (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) =
      datasetProb δ j ω * datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m * datasetProb δ j ω -
        ((1 / 4 : ℝ) ^ D) ^ m * datasetProb δ k ω +
        ((1 / 4 : ℝ) ^ D) ^ m * ((1 / 4 : ℝ) ^ D) ^ m := fun ω => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, data_mass,
    cmass, data_prod, pair_ne δ j k hjk]
  ring

theorem G_diag {m D : ℕ} (δ : ℝ) (j : Fin D) :
    ∑ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
      (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) =
      ((1 / 4 : ℝ) ^ D) ^ m * ((1 + δ ^ 2) ^ m - 1) := by
  have e : ∀ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
      (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) =
      datasetProb δ j ω * datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m * datasetProb δ j ω -
        ((1 / 4 : ℝ) ^ D) ^ m * datasetProb δ j ω +
        ((1 / 4 : ℝ) ^ D) ^ m * ((1 / 4 : ℝ) ^ D) ^ m := fun ω => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, data_mass,
    cmass, data_prod, pair_sq, mul_pow]
  ring

def Tdev {m D : ℕ} (δ : ℝ) (ω : Dataset m D) : ℝ :=
  ∑ j : Fin D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m)

theorem K_formula {m D : ℕ} (δ : ℝ) :
    ∑ ω : Dataset m D, Tdev δ ω ^ 2 =
      (D : ℝ) * (((1 / 4 : ℝ) ^ D) ^ m * ((1 + δ ^ 2) ^ m - 1)) := by
  have hsq : ∀ ω : Dataset m D, Tdev δ ω ^ 2 = ∑ j : Fin D, ∑ k : Fin D,
      (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
        (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) := by
    intro ω
    rw [Tdev, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hrow : ∀ j : Fin D, ∑ k : Fin D, ∑ ω : Dataset m D,
      (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
        (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) =
      ((1 / 4 : ℝ) ^ D) ^ m * ((1 + δ ^ 2) ^ m - 1) := by
    intro j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun k _ hk => G_ne (m := m) δ j k (fun h => hk h.symm))]
    exact G_diag δ j
  calc ∑ ω : Dataset m D, Tdev δ ω ^ 2
      = ∑ ω : Dataset m D, ∑ j : Fin D, ∑ k : Fin D,
          (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
            (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) :=
        Finset.sum_congr rfl (fun ω _ => hsq ω)
    _ = ∑ j : Fin D, ∑ k : Fin D, ∑ ω : Dataset m D,
          (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) *
            (datasetProb δ k ω - ((1 / 4 : ℝ) ^ D) ^ m) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ _j : Fin D, ((1 / 4 : ℝ) ^ D) ^ m * ((1 + δ ^ 2) ^ m - 1) :=
        Finset.sum_congr rfl (fun j _ => hrow j)
    _ = (D : ℝ) * (((1 / 4 : ℝ) ^ D) ^ m * ((1 + δ ^ 2) ^ m - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lower_bound {m D : ℕ} (δ α β : ℝ) (ψ : Dataset m D → ℝ)
    (hfa : (∑ ω : Dataset m D, nullDatasetProb ω * ψ ω) ≤ α)
    (hmiss : ∀ j : Fin D, (∑ ω : Dataset m D, datasetProb δ j ω * (1 - ψ ω)) ≤ β) :
    (D : ℝ) * (1 - α - β) ≤ ∑ ω : Dataset m D, Tdev δ ω * ψ ω := by
  have hj : ∀ j : Fin D, 1 - α - β ≤
      ∑ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) * ψ ω := by
    intro j
    have e : ∑ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) * ψ ω =
        ∑ ω : Dataset m D, datasetProb δ j ω -
          ∑ ω : Dataset m D, datasetProb δ j ω * (1 - ψ ω) -
          ∑ ω : Dataset m D, nullDatasetProb ω * ψ ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [null_eq_c]
      ring
    rw [e, data_mass]
    linarith [hmiss j]
  have hX : ∑ ω : Dataset m D, Tdev δ ω * ψ ω =
      ∑ j : Fin D, ∑ ω : Dataset m D, (datasetProb δ j ω - ((1 / 4 : ℝ) ^ D) ^ m) * ψ ω := by
    simp only [Tdev, Finset.sum_mul]
    exact Finset.sum_comm
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin D))) => hj j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [hX]
  exact hs

theorem cs_point (T c X p : ℝ) : 2 * c * X * (T * p) ≤ T ^ 2 + c ^ 2 * X ^ 2 * p ^ 2 := by
  nlinarith [sq_nonneg (T - c * X * p)]

theorem psi_bound (c p : ℝ) (hc : 0 ≤ c) (h0 : 0 ≤ p) (h1 : p ≤ 1) : c * p ^ 2 ≤ c := by
  nlinarith [mul_nonneg hc (mul_nonneg h0 (sub_nonneg.2 h1)), mul_nonneg hc (sub_nonneg.2 h1)]

theorem le_cam_algebra {D c X S Q g : ℝ} (hD : 0 < D) (hc : 0 < c) (hg : 0 ≤ g)
    (h1 : D * g ≤ X) (hS : c * S ≤ 1)
    (h2 : 2 * c * X * X ≤ D * (c * (Q - 1)) + c ^ 2 * X ^ 2 * S) :
    D * g ^ 2 ≤ Q - 1 := by
  have h3 : c * X ^ 2 * (c * S) ≤ c * X ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hc.le (sq_nonneg X))
  have h4 : c * X ^ 2 ≤ c * (D * (Q - 1)) := by
    first | linarith | nlinarith [h2, h3]
  have h5 : X ^ 2 ≤ D * (Q - 1) := by
    first | exact le_of_mul_le_mul_left h4 hc | nlinarith [h4, hc]
  have hDg : 0 ≤ D * g := mul_nonneg hD.le hg
  have h6 : (D * g) * (D * g) ≤ X * X := by
    first | exact mul_le_mul h1 h1 hDg (hDg.trans h1) | nlinarith [h1, hDg]
  have h7 : D * (D * g ^ 2) ≤ D * (Q - 1) := by
    first | linarith | nlinarith [h5, h6]
  first | exact le_of_mul_le_mul_left h7 hD | nlinarith [h7, hD]

end Kernel

/-- **1. Exact Single-Probe Marginal Blindness (`D_KL = 0`)**: projecting out the second coordinate of
every pair collapses `pairProb δ j` identically onto the uniform `(1/2)^D` law `∏ _i, 1/2` for every
hidden axis `j ∈ Fin D` and every correlation `δ` — single probes carry zero information about `j` or `δ`. -/
theorem single_probe_marginal_blindness {D : ℕ} (δ : ℝ) (j : Fin D) (u : Fin D → Bool) :
    (∑ v : Fin D → Bool, pairProb δ j (fun i => (u i, v i))) = (1 / 2 : ℝ) ^ D := by
  refine (Kernel.sum_pi_prod
    (fun (i : Fin D) (b : Bool) => Kernel.q δ j i (u i, b))).trans ?_
  simp only [Kernel.coord_half]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **2. Exact Orthogonal Chi-Square Mixture Identity & Le Cam Minimax Sample-Complexity Lower Bound**:
for `D ≥ 1`, effective pair contrast `δ = ρ * (1 - 2 * ε) ^ 2` (`|δ| ≤ 1`), and **every** randomized
testing rule `ψ : Dataset m D → ℝ` (`0 ≤ ψ ω ≤ 1`, outputting probability of declaring signal present),
if `ψ` achieves false-alarm rate `≤ α` under `nullDatasetProb` and worst-case missed-detection rate
`≤ β` across all `j ∈ Fin D` (`α + β ≤ 1`), then `pairProb δ j` is a genuine nonnegative law and
`(D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1`. -/
theorem lecam_minimax_multiple_axis_sample_bound_with_nonneg {m D : ℕ} (hD : 1 ≤ D)
    (δ α β : ℝ) (hδ : |δ| ≤ 1)
    (ψ : Dataset m D → ℝ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1)
    (h_false_alarm : (∑ ω : Dataset m D, nullDatasetProb ω * ψ ω) ≤ α)
    (h_missed : ∀ j : Fin D, (∑ ω : Dataset m D, datasetProb δ j ω * (1 - ψ ω)) ≤ β)
    (h_nontrivial : α + β ≤ 1) :
    (∀ (j : Fin D) (x : PairSample D), 0 ≤ pairProb δ j x) ∧
      (D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1 := by
  refine ⟨fun j x => Kernel.pairProb_nonneg hδ j x, ?_⟩
  have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hc : (0 : ℝ) < ((1 / 4 : ℝ) ^ D) ^ m := pow_pos (pow_pos (by norm_num) D) m
  have hg : 0 ≤ 1 - α - β := by linarith
  have h1 := Kernel.lower_bound δ α β ψ h_false_alarm h_missed
  obtain ⟨X, hX⟩ : ∃ X : ℝ, (∑ ω : Dataset m D, Kernel.Tdev δ ω * ψ ω) = X := ⟨_, rfl⟩
  rw [hX] at h1
  have hS : ((1 / 4 : ℝ) ^ D) ^ m * ∑ ω : Dataset m D, ψ ω ^ 2 ≤ 1 := by
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset (Dataset m D))) =>
      Kernel.psi_bound (((1 / 4 : ℝ) ^ D) ^ m) (ψ ω) hc.le (hψ0 ω) (hψ1 ω))
    rw [← Finset.mul_sum, Kernel.cmass] at hs
    exact hs
  have h2 := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset (Dataset m D))) =>
    Kernel.cs_point (Kernel.Tdev δ ω) (((1 / 4 : ℝ) ^ D) ^ m) X (ψ ω))
  rw [← Finset.mul_sum, hX, Finset.sum_add_distrib, ← Finset.mul_sum, Kernel.K_formula] at h2
  exact Kernel.le_cam_algebra hD0 hc hg h1 hS h2

/-- Exact `Challenge.lean` minimax sample-complexity bound across `D` candidate axes. -/
theorem lecam_minimax_multiple_axis_sample_bound {m D : ℕ} (hD : 1 ≤ D)
    (δ α β : ℝ) (hδ : |δ| ≤ 1)
    (ψ : Dataset m D → ℝ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1)
    (h_false_alarm : (∑ ω : Dataset m D, nullDatasetProb ω * ψ ω) ≤ α)
    (h_missed : ∀ j : Fin D, (∑ ω : Dataset m D, datasetProb δ j ω * (1 - ψ ω)) ≤ β)
    (h_nontrivial : α + β ≤ 1) :
    (D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1 :=
  (lecam_minimax_multiple_axis_sample_bound_with_nonneg
    hD δ α β hδ ψ hψ0 hψ1 h_false_alarm h_missed h_nontrivial).2

end

end ActionSufficiency.OP4
