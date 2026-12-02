/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.UnexpectedCorrelations
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open Domains.Biology.Omics.UnexpectedCorrelations

namespace DomainsTest.Biology.Omics.UnexpectedCorrelations

/-! ### A three-gene network

The root `0` regulates gene `1` with weight `2` and gene `2` with weight `-1`, and gene `1`
regulates gene `2` with weight `3`. -/

/-- The weight matrix: `B v u` is the weight of the edge `u → v`. -/
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 2, 0, 0; -1, 3, 0]

theorem B_strict : ∀ v u : Fin 3, v ≤ u → B v u = 0 := by
  intro v u h
  fin_cases v <;> fin_cases u <;> simp_all [B, Fin.le_def]

theorem B_root : ∀ u : Fin 3, B 0 u = 0 := by
  intro u
  fin_cases u <;> simp [B]

/-- The total path coefficients of the network. -/
noncomputable def W (u v : Fin 3) : ℝ := ∑ p ∈ increasingPaths u v, pathWeight B p

/-- The total effects `(1 - B)⁻¹ = 1 + B + B²` (`B` is nilpotent): `N v u` is the effect of `u`
on `v`. -/
def N : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 2, 1, 0; 5, 3, 1]

theorem inv_one_sub_B : (1 - B)⁻¹ = N := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, N, Matrix.mul_apply, Fin.sum_univ_three]

theorem W_eq (u v : Fin 3) : W u v = N v u := by
  rw [pathCoefficient_eq_inv B_strict (W := W) (fun _ _ => rfl), inv_one_sub_B]

/-- The two paths `0 → 2` and `0 → 1 → 2` give `a_2 = -1 + 2 * 3 = 5`; also `a_0 = 1` and
`a_1 = 2`. -/
example : W 0 0 = 1 ∧ W 0 1 = 2 ∧ W 0 2 = 5 ∧ W 1 2 = 3 := by
  simp [W_eq, N]

example : W 0 2 = B 2 0 + B 1 0 * B 2 1 := by
  rw [W_eq]
  simp [B, N]
  norm_num

/-! ### Equilibrium states with Gaussian root and noise variables

On the product space `Fin 3 → ℝ`, coordinate `i` is the exogenous variable of gene `i`: the root
variable is Gaussian with mean `m` and variance `1`, and the noise variables are Gaussian with
mean `0` and variance `τ`, all independent. These states witness the hypotheses of the claim. -/

/-- The laws of the exogenous variables. -/
noncomputable def law (m : ℝ) (τ : NNReal) (i : Fin 3) : Measure ℝ :=
  if i = 0 then gaussianReal m 1 else gaussianReal 0 τ

instance (m : ℝ) (τ : NNReal) (i : Fin 3) : IsProbabilityMeasure (law m τ i) := by
  unfold law
  split_ifs <;> infer_instance

/-- The exogenous variable of gene `i`. -/
def e (i : Fin 3) (ω : Fin 3 → ℝ) : ℝ := ω i

/-- The expression levels `M = N e`, which solve the structural equations. -/
def M (v : Fin 3) (ω : Fin 3 → ℝ) : ℝ := ∑ u, N v u * ω u

theorem memLp_law (m : ℝ) (τ : NNReal) (i : Fin 3) : MemLp id 2 (law m τ i) := by
  unfold law
  split_ifs
  · exact memLp_id_gaussianReal 2
  · exact memLp_id_gaussianReal 2

theorem integral_e (m : ℝ) (τ : NNReal) (i : Fin 3) :
    ∫ ω, e i ω ∂Measure.pi (law m τ) = if i = 0 then m else 0 := by
  calc ∫ ω, e i ω ∂Measure.pi (law m τ)
      = ∫ x, id x ∂(Measure.pi (law m τ)).map (Function.eval i) :=
        (integral_map (μ := Measure.pi (law m τ)) (φ := Function.eval i) (f := (id : ℝ → ℝ))
          (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, id x ∂law m τ i := by rw [(measurePreserving_eval (law m τ) i).map_eq]
    _ = if i = 0 then m else 0 := by
        unfold law
        split_ifs <;> simp [integral_id_gaussianReal]

theorem variance_e (m : ℝ) (τ : NNReal) (i : Fin 3) :
    Var[e i; Measure.pi (law m τ)] = if i = 0 then 1 else (τ : ℝ) := by
  calc Var[e i; Measure.pi (law m τ)]
      = Var[fun ω => id (Function.eval i ω); Measure.pi (law m τ)] := rfl
    _ = Var[id; law m τ i] :=
        (measurePreserving_eval (law m τ) i).variance_fun_comp (f := id) aemeasurable_id
    _ = if i = 0 then 1 else (τ : ℝ) := by
        unfold law
        split_ifs <;> simp [variance_id_gaussianReal]

theorem isEquilibriumState (m : ℝ) (τ : NNReal) :
    IsEquilibriumState B 0 (Measure.pi (law m τ)) e M where
  structural v ω := by
    fin_cases v <;> simp [M, B, N, e, Fin.sum_univ_three]; ring
  indep := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  memLp i := (memLp_law m τ i).comp_measurePreserving (measurePreserving_eval (law m τ) i)
  integral_noise i hi := by simp [integral_e, hi]

theorem M_zero : M 0 = e 0 := by
  funext ω
  simp [M, N, e, Fin.sum_univ_three]

/-- **Non-vacuity of the claim.** For a small enough noise variance `τ > 0`, every pair of genes
of the network is an expected link between the states whose root variables have means `1` and
`0` and variance `1`. -/
example : ∃ τ : NNReal, 0 < τ ∧ ∀ v w : Fin 3,
    let P := Measure.pi (law 1 τ)
    let Q := Measure.pi (law 0 τ)
    0 < (P[M v] - Q[M v]) * (P[M w] - Q[M w]) * cov[M v, M w; P] ∧
      0 < (P[M v] - Q[M v]) * (P[M w] - Q[M w]) * cov[M v, M w; Q] := by
  obtain ⟨σ₀, hσ₀, h⟩ := (low_noise_no_unexpected_correlations.{0, 0, 0, 0, 0, 0, 0} B_strict
    B_root (W := W) fun _ _ => rfl).2.2.1 1 1 one_pos one_pos
  have hτ : 0 < σ₀ ^ 2 / 2 := by positivity
  let τ : NNReal := ⟨σ₀ ^ 2 / 2, hτ.le⟩
  refine ⟨τ, NNReal.coe_pos.mp hτ,
    fun v w => h (isEquilibriumState 1 τ) (isEquilibriumState 0 τ) ?_ ?_ ?_ ?_ v w ?_⟩
  · simp [M_zero, integral_e]
  · simp [M_zero, variance_e]
  · simp [M_zero, variance_e]
  · intro u hu
    simp only [variance_e, hu, ite_false]
    change σ₀ ^ 2 / 2 < σ₀ ^ 2 ∧ σ₀ ^ 2 / 2 < σ₀ ^ 2
    constructor <;> linarith [pow_pos hσ₀ 2]
  · fin_cases v <;> fin_cases w <;> simp [W_eq, N]

/-- The expansion in the state with root mean `m`: `cov(M_1, M_2) = a_1 a_2 Var(M_0) +
cov(η_1, η_2)`, with `a_1 a_2 = 2 * 5` and `cov(η_1, η_2) = W 1 1 * W 1 2 * τ = 3 τ`. -/
example (m : ℝ) (τ : NNReal) : cov[M 1, M 2; Measure.pi (law m τ)] = 10 + 3 * τ := by
  have h := (isEquilibriumState m τ).covariance_expression B_strict B_root (W := W)
    (fun _ _ => rfl) (η := fun v ω => M v ω - W 0 v * M 0 ω) (fun _ _ => rfl) 1 2
  rw [h, (isEquilibriumState m τ).covariance_noise B_strict B_root (W := W) (fun _ _ => rfl)
    (fun _ _ => rfl), M_zero, variance_e]
  simp [W_eq, N, Finset.sum_erase_eq_sub, Fin.sum_univ_three, variance_e]
  ring

/-! ### Genes with no net dependence on the root

In the network with weight matrix `B₂`, gene `2` has no regulator, so `a_2 = 0`. Then `Δ_2 = 0`,
and the pair `1, 2` is an unexpected link at every noise level: the hypothesis `a_v * a_w ≠ 0` of
the claim cannot be dropped. -/

/-- The root `0` regulates gene `1` with weight `2`; gene `2` is unregulated. -/
def B₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 2, 0, 0; 0, 0, 0]

/-- The total effects `(1 - B₂)⁻¹`. -/
def N₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 2, 1, 0; 0, 0, 1]

theorem B₂_strict : ∀ v u : Fin 3, v ≤ u → B₂ v u = 0 := by
  intro v u h
  fin_cases v <;> fin_cases u <;> simp_all [B₂, Fin.le_def]

theorem B₂_root : ∀ u : Fin 3, B₂ 0 u = 0 := by
  intro u
  fin_cases u <;> simp [B₂]

theorem inv_one_sub_B₂ : (1 - B₂)⁻¹ = N₂ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₂, N₂, Matrix.mul_apply, Fin.sum_univ_three]

/-- The expression levels `M₂ = N₂ e`. -/
def M₂ (v : Fin 3) (ω : Fin 3 → ℝ) : ℝ := ∑ u, N₂ v u * ω u

theorem isEquilibriumState₂ (m : ℝ) (τ : NNReal) :
    IsEquilibriumState B₂ 0 (Measure.pi (law m τ)) e M₂ where
  structural v ω := by
    fin_cases v <;> simp [M₂, B₂, N₂, e, Fin.sum_univ_three]
  indep := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  memLp i := (memLp_law m τ i).comp_measurePreserving (measurePreserving_eval (law m τ) i)
  integral_noise i hi := by simp [integral_e, hi]

example (τ τ' : NNReal) :
    let P := Measure.pi (law 1 τ)
    let Q := Measure.pi (law 0 τ')
    ¬ 0 < (P[M₂ 1] - Q[M₂ 1]) * (P[M₂ 2] - Q[M₂ 2]) * cov[M₂ 1, M₂ 2; P] := by
  intro P Q
  have hW : ∀ u v : Fin 3, (∑ p ∈ increasingPaths u v, pathWeight B₂ p) = N₂ v u := fun u v => by
    rw [← inv_one_sub_apply_eq_sum_pathWeight B₂_strict, inv_one_sub_B₂]
  rw [(isEquilibriumState₂ 1 τ).sub_integral_expression (isEquilibriumState₂ 0 τ') B₂_strict
    B₂_root (W := fun u v => ∑ p ∈ increasingPaths u v, pathWeight B₂ p) (fun _ _ => rfl) 2, hW]
  simp [N₂]

/-! ### The idealized error estimate

Three links, of which `1` and `2` are false: on a fair coin, link `1` is unexpected on heads and
link `2` on tails, and the true link `0` never is. -/

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The unexpected-link events. -/
def U (ℓ : Fin 3) : Set Bool := if ℓ = 0 then ∅ else if ℓ = 1 then {true} else {false}

example : ∫ ω, 2 * (∑ ℓ ∈ univ, (U ℓ).indicator (1 : Bool → ℝ) ω) / (#(univ : Finset (Fin 3)) : ℝ)
      ∂coin = 2 / 3 ∧
    ∫ ω, ∑ ℓ ∈ ({1, 2} : Finset (Fin 3)), (U ℓ)ᶜ.indicator (1 : Bool → ℝ) ω ∂coin = 1 := by
  have h := (low_noise_no_unexpected_correlations.{0, 0, 0, 0, 0, 0, 0} B_strict B_root (W := W)
    fun _ _ => rfl).2.2.2 univ {1, 2} (Finset.subset_univ _) (μ := coin) U
    (fun _ _ => MeasurableSet.of_discrete)
    (fun ℓ _ hℓ => by
      fin_cases ℓ <;> simp_all [U])
    (fun ℓ hℓ => by
      fin_cases ℓ <;> simp_all [U, coin, Measure.real])
  norm_num at h ⊢
  exact h

end DomainsTest.Biology.Omics.UnexpectedCorrelations
