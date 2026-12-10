/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AsymmetricREINFORCE
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymmetric REINFORCE tests

On two responses with the uniform behavior policy `μ = (1/2, 1/2)`:

* With rewards `1, 0` the expected reward is `1/2`. For the baseline `V = 1/4`, the weights
  `μ(y)(r(y) - V)` are `3/8, -1/8`, the threshold is `τ = 1/8 > 0`, and the limit policy is
  `(1, 0)`: the response whose reward is below the baseline leaves the support.
* With rewards `1, 1/2` and the baseline `V = 0`, below every reward, the threshold is `0` and the
  limit policy `(2/3, 1/3)` is proportional to `μ(y)(r(y) - V)`.
* With rewards `1, 0`, the baseline `0` and the uniform policy, the objective is `log (1/2) / 2`.
* A constant family of policies has the zero direction.
* A family with a nonzero direction: on `ℝ^1`, `π_θ = (σ(θ_0), 1 - σ(θ_0))` with the logistic
  function `σ(t) = e^t / (e^t + 1)`. With rewards `1, 0` and the baseline `0`, the direction at
  `θ = 0` is `(1/2)(1)(1 - σ(0)) e_0 = (1/4) e_0`.
* Constant rewards: for `r = c` and any baseline `V < c`, the threshold is `0` and `T_V μ = μ`, for
  every `μ` on every finite set.
* One response: on `Unit`, for every reward, baseline `V < V^μ` and `μ`, `T_V μ` gives the
  response probability `1`.
* A behavior policy without full support, the Dirac policy at the first response, with rewards
  `1, 0` and the baseline `0`: the threshold is `0` and the limit policy is that Dirac policy.
* Negative controls for the hypothesis `V < V^μ` of the threshold, with rewards `1, 0`: at the
  baseline `V = V^μ = 1/2` the threshold equation has the two solutions `τ = 1` and `τ = 2`, so
  uniqueness fails; at the baseline `V = 1 > V^μ` it has no solution, so existence fails.
-/

@[expose] public section

namespace Cslib.MachineLearning.AsymmetricREINFORCETests

open Convexity Finset
open Cslib.MachineLearning.AsymmetricREINFORCE
open scoped Gradient

/-- The uniform policy on two responses. -/
noncomputable def unif : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2]
  nonneg y := by fin_cases y <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num [Fin.sum_univ_two]

lemma unif_weights (y : Fin 2) : unif.weights y = 1 / 2 := by
  fin_cases y <;> simp [unif]

lemma unif_pos (y : Fin 2) : 0 < unif.weights y := by
  rw [unif_weights]
  norm_num

/-- The rewards `1, 0`. -/
noncomputable def r₁ : Fin 2 → ℝ := ![1, 0]

/-- The rewards `1, 1/2`. -/
noncomputable def r₂ : Fin 2 → ℝ := ![1, 1 / 2]

lemma expectedReward_r₁ : expectedReward r₁ unif = 1 / 2 := by
  simp [expectedReward, Fin.sum_univ_two, unif_weights, r₁]

lemma expectedReward_r₂ : expectedReward r₂ unif = 3 / 4 := by
  simp [expectedReward, Fin.sum_univ_two, unif_weights, r₂]
  norm_num

lemma lt_r₁ : (1 / 4 : ℝ) < expectedReward r₁ unif := by
  rw [expectedReward_r₁]
  norm_num

lemma lt_r₂ : (0 : ℝ) < expectedReward r₂ unif := by
  rw [expectedReward_r₂]
  norm_num

/-- For the rewards `1, 0` and the baseline `1/4`, the threshold is `1/8`. -/
theorem threshold_r₁ : threshold unif r₁ (1 / 4) lt_r₁ = 1 / 8 := by
  refine (eq_threshold unif r₁ lt_r₁ ?_).symm
  rw [expectedReward_r₁]
  simp only [Fin.sum_univ_two, unif_weights, r₁]
  norm_num

/-- The limit policy for the rewards `1, 0` and the baseline `1/4` puts all its mass on the first
response: the second one, whose reward is below the baseline, leaves the support. -/
theorem limitPolicy_r₁ (y : Fin 2) :
    (limitPolicy unif r₁ (1 / 4) lt_r₁).weights y = ![1, 0] y := by
  rw [limitPolicy_weights, threshold_r₁, expectedReward_r₁, unif_weights]
  fin_cases y <;> norm_num [r₁]

/-- For the rewards `1, 1/2` and the baseline `0`, the threshold is `0`. -/
theorem threshold_r₂ : threshold unif r₂ 0 lt_r₂ = 0 := by
  refine (eq_threshold unif r₂ lt_r₂ ?_).symm
  rw [expectedReward_r₂]
  simp only [Fin.sum_univ_two, unif_weights, r₂]
  norm_num

/-- For a baseline below every reward, the limit policy is proportional to `μ(y)(r(y) - V)`. -/
theorem limitPolicy_r₂ (y : Fin 2) :
    (limitPolicy unif r₂ 0 lt_r₂).weights y = ![2 / 3, 1 / 3] y := by
  rw [limitPolicy_weights, threshold_r₂, expectedReward_r₂, unif_weights]
  fin_cases y <;> norm_num [r₂]

/-- The objective of the uniform policy for the rewards `1, 0` and the baseline `0`. -/
theorem objective_unif : objective unif r₁ 0 ⟨unif, unif_pos⟩ = Real.log (1 / 2) / 2 := by
  simp only [objective, Fin.sum_univ_two, unif_weights, r₁]
  norm_num
  ring

/-- The constant family of the uniform policy on all of `ℝ^d`. -/
noncomputable def constFamily (d : ℕ) : PositivePolicyFamily (Fin 2) d where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  policy _ := unif
  pos _ _ := unif_pos
  differentiableAt_log _ _ _ := differentiableAt_const _

/-- A constant family of policies has the zero direction. -/
theorem direction_constFamily (d : ℕ) (V : ℝ) (θ : (constFamily d).domain) :
    direction unif r₁ V (constFamily d) θ = 0 := by
  simp [direction, constFamily]

/-- The Dirac policy at the first response. -/
noncomputable def dirac₀ : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1, 0]
  nonneg y := by fin_cases y <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num [Fin.sum_univ_two]

lemma dirac₀_weights (y : Fin 2) : dirac₀.weights y = ![1, 0] y := by
  fin_cases y <;> simp [dirac₀]

lemma expectedReward_dirac₀ : expectedReward r₁ dirac₀ = 1 := by
  simp [expectedReward, Fin.sum_univ_two, dirac₀_weights, r₁]

lemma lt_dirac₀ : (0 : ℝ) < expectedReward r₁ dirac₀ := by
  rw [expectedReward_dirac₀]
  norm_num

/-- For the Dirac behavior policy, the rewards `1, 0` and the baseline `0`, the threshold is `0`. -/
theorem threshold_dirac₀ : threshold dirac₀ r₁ 0 lt_dirac₀ = 0 := by
  refine (eq_threshold dirac₀ r₁ lt_dirac₀ ?_).symm
  rw [expectedReward_dirac₀]
  simp only [Fin.sum_univ_two, dirac₀_weights, r₁]
  norm_num

/-- A behavior policy without full support: the limit policy of the Dirac policy is itself. -/
theorem limitPolicy_dirac₀ (y : Fin 2) :
    (limitPolicy dirac₀ r₁ 0 lt_dirac₀).weights y = dirac₀.weights y := by
  rw [limitPolicy_weights, threshold_dirac₀, expectedReward_dirac₀, dirac₀_weights]
  fin_cases y <;> norm_num [r₁]

/-- A negative control: at the baseline `V = V^μ = 1/2`, outside `V < V^μ`, the threshold
equation has two solutions. -/
theorem not_existsUnique_threshold_eq :
    ¬ ∃! τ : ℝ, ∑ y, max (unif.weights y * (r₁ y - 1 / 2) - τ) 0 =
      expectedReward r₁ unif - 1 / 2 := by
  rintro ⟨τ, -, huniq⟩
  have h : ∀ τ' : ℝ, 1 ≤ τ' → ∑ y, max (unif.weights y * (r₁ y - 1 / 2) - τ') 0 =
      expectedReward r₁ unif - 1 / 2 := by
    intro τ' hτ'
    rw [expectedReward_r₁]
    simp only [Fin.sum_univ_two, unif_weights, r₁]
    norm_num
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num
  have h₁ := huniq 1 (h 1 le_rfl)
  have h₂ := huniq 2 (h 2 (by norm_num))
  norm_num [← h₂] at h₁

/-- A negative control: at the baseline `V = 1 > V^μ`, outside `V < V^μ`, the threshold equation
has no solution. -/
theorem not_exists_threshold_gt :
    ¬ ∃ τ : ℝ, ∑ y, max (unif.weights y * (r₁ y - 1) - τ) 0 = expectedReward r₁ unif - 1 := by
  rintro ⟨τ, hτ⟩
  have hnonneg : 0 ≤ ∑ y, max (unif.weights y * (r₁ y - 1) - τ) 0 :=
    sum_nonneg fun y _ => le_max_right _ _
  rw [hτ, expectedReward_r₁] at hnonneg
  norm_num at hnonneg

/-! ### A family with a nonzero direction -/

/-- The logistic function `σ(t) = e^t / (e^t + 1)`. -/
noncomputable def sig (t : ℝ) : ℝ := Real.exp t / (Real.exp t + 1)

lemma sig_pos (t : ℝ) : 0 < sig t := div_pos (Real.exp_pos t) (by positivity)

lemma sig_lt_one (t : ℝ) : sig t < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

lemma sig_zero : sig 0 = 1 / 2 := by
  norm_num [sig]

/-- The derivative of `σ` is `e^t / (e^t + 1)^2`. -/
lemma hasDerivAt_sig (t : ℝ) : HasDerivAt sig (Real.exp t / (Real.exp t + 1) ^ 2) t := by
  have hden : Real.exp t + 1 ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).add_const 1) hden
  convert h using 1
  · rfl
  · ring

/-- The derivative of `log σ` is `1 - σ`. -/
lemma hasDerivAt_log_sig (t : ℝ) : HasDerivAt (fun t => Real.log (sig t)) (1 - sig t) t := by
  have hden : Real.exp t + 1 ≠ 0 := by positivity
  convert (hasDerivAt_sig t).log (sig_pos t).ne' using 1
  simp only [sig]
  field_simp
  ring

/-- The policy `(σ(t), 1 - σ(t))` on two responses. -/
noncomputable def sigPolicy (t : ℝ) : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![sig t, 1 - sig t]
  nonneg y := by fin_cases y <;> simp [(sig_pos t).le, (sig_lt_one t).le]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two]

lemma sigPolicy_weights (t : ℝ) (y : Fin 2) : (sigPolicy t).weights y = ![sig t, 1 - sig t] y := by
  fin_cases y <;> simp [sigPolicy]

lemma differentiableAt_proj (θ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 1) => θ 0) θ :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt

/-- The family `π_θ = (σ(θ_0), 1 - σ(θ_0))` on two responses, with parameters in `ℝ^1`. -/
noncomputable def sigFamily : PositivePolicyFamily (Fin 2) 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  policy θ := sigPolicy (θ 0)
  pos θ _ y := by
    rw [sigPolicy_weights]
    fin_cases y
    · exact sig_pos _
    · simpa using sig_lt_one (θ 0)
  differentiableAt_log θ _ y := by
    have hs0 := (hasDerivAt_sig (θ 0)).differentiableAt.comp θ (differentiableAt_proj θ)
    have hs : DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 1) => sig (θ 0)) θ := hs0
    simp only [sigPolicy_weights]
    fin_cases y
    · exact hs.log (sig_pos _).ne'
    · simpa using (hs.const_sub 1).log (sub_pos.2 (sig_lt_one _)).ne'

/-- The gradient of `θ ↦ log σ(θ_0)` is `(1 - σ(θ_0)) e_0`. -/
lemma gradient_log_sig (θ : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun θ' : EuclideanSpace ℝ (Fin 1) => Real.log (sig (θ' 0))) θ =
      (1 - sig (θ 0)) • EuclideanSpace.single 0 1 := by
  refine HasGradientAt.gradient ?_
  have h := (hasDerivAt_log_sig (θ 0)).comp_hasFDerivAt θ
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      ((1 - sig (θ 0)) • EuclideanSpace.single 0 1) =
        (1 - sig (θ 0)) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hasGradientAt_iff_hasFDerivAt, hd]
  exact h

/-- A nonzero direction: `(1/4) e_0` at `θ = 0`, for rewards `1, 0` and the baseline `0`. -/
theorem direction_sigFamily :
    direction unif r₁ 0 sigFamily ⟨0, Set.mem_univ _⟩ =
      (1 / 4 : ℝ) • EuclideanSpace.single 0 1 := by
  have h0 : (fun θ' : EuclideanSpace ℝ (Fin 1) => Real.log ((sigFamily.policy θ').weights 0)) =
      fun θ' => Real.log (sig (θ' 0)) := by
    funext θ'
    simp [sigFamily, sigPolicy_weights]
  simp only [direction, Fin.sum_univ_two, unif_weights, r₁]
  rw [h0, gradient_log_sig]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_zero, zero_smul, add_zero,
    smul_smul]
  congr 1
  rw [show (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 from rfl, sig_zero]
  norm_num

theorem direction_sigFamily_ne_zero : direction unif r₁ 0 sigFamily ⟨0, Set.mem_univ _⟩ ≠ 0 := by
  rw [direction_sigFamily]
  refine smul_ne_zero (by norm_num) fun h => ?_
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp at this

/-! ### Constant rewards and a single response -/

/-- For constant rewards `r = c` and a baseline `V < c`, the threshold is `0`. -/
theorem threshold_const {Y : Type*} [Fintype Y] (μ : StdSimplex ℝ Y) {c V : ℝ}
    (hV : V < expectedReward (fun _ => c) μ) : threshold μ (fun _ => c) V hV = 0 := by
  have hc : expectedReward (fun _ : Y => c) μ = c := by
    rw [expectedReward, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  have hcV : 0 < c - V := by rw [← hc]; exact sub_pos.2 hV
  refine (eq_threshold μ _ hV ?_).symm
  rw [hc]
  simp only [sub_zero]
  calc ∑ y, max (μ.weights y * (c - V)) 0 = ∑ y, μ.weights y * (c - V) :=
        Finset.sum_congr rfl fun y _ => max_eq_left (mul_nonneg (μ.nonneg y) hcV.le)
    _ = c - V := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- For constant rewards `r = c` and a baseline `V < c`, `T_V μ = μ`. -/
theorem limitPolicy_const {Y : Type*} [Fintype Y] (μ : StdSimplex ℝ Y) {c V : ℝ}
    (hV : V < expectedReward (fun _ => c) μ) (y : Y) :
    (limitPolicy μ (fun _ => c) V hV).weights y = μ.weights y := by
  have hc : expectedReward (fun _ : Y => c) μ = c := by
    rw [expectedReward, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  have hcV : 0 < c - V := by rw [← hc]; exact sub_pos.2 hV
  rw [limitPolicy_weights, threshold_const, hc, sub_zero,
    max_eq_left (mul_nonneg (μ.nonneg y) hcV.le), mul_div_assoc, div_self hcV.ne', mul_one]

/-- With a single response, `T_V μ` gives it the probability `1`. -/
theorem limitPolicy_unit (μ : StdSimplex ℝ Unit) (r : Unit → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) : (limitPolicy μ r V hV).weights () = 1 := by
  have h := (limitPolicy μ r V hV).total_of_fintype
  rwa [Fintype.sum_unique] at h

end Cslib.MachineLearning.AsymmetricREINFORCETests
