/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Operator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Eigenvalues and stationary points of the constrained adaptive dynamics of the team game

The constrained operator `A` of the adaptive dynamics of the team game has, on `L^p[0, 1]`, no
eigenvector other than the constants, whose eigenvalue is `0`, so its stationary points are the
constants.

## Implementation notes

The results of this module are undocumented; the page theorem
`Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` collects them:

* `eq_constLp_of_adaptiveOperator_eq`: on `L^p[0, 1]`, `1 ≤ p ≤ ∞`, if `A f = λ f` with `f ≠ 0`,
  then `λ = 0` and `f` is constant.
* `adaptiveOperator_eq_zero_iff`: `A f = 0` exactly when `f` is constant.

The proofs:

* `A f` has the continuous representative
  `x ↦ ∇E(f)(x) - 12 H(w(f)) (x - 1/2) ∫₀¹ (y - 1/2) ∇E(f)(y) dy` (`adaptiveFun`).
* For the eigenvalue `0`, this representative vanishes on `[0, 1]`, so `∫₀ˣ f` is linear and `f`
  is constant almost everywhere by the Lebesgue differentiation theorem.
* For an eigenvalue `λ ≠ 0`, `f = λ⁻¹ A f` is bounded, and `λ ∫₀¹ f² = ∫₀¹ f A f = 0`: where
  `w(f) < 0`, by the antisymmetry `∫₀¹ f ∇E(f) = E[f, f] = 0`; where `w(f) ≥ 0`, because then
  `λ w(f) = w(A f) = 0`, so `w(f) = 0` and `∫₀¹ f A f = E[f, f] - 12 w(∇E(f)) w(f) = 0`. This
  replaces the differential equation of the source's proof.
* The eigenvalue `λ` is real, as `L^p[0, 1]` is a space of real functions; for a real `f ≠ 0`,
  `A f = λ f` forces `λ` to be real in any case.

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  Theorem 3.4 and Proposition 3.6.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.TeamGame

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-! ### A continuous representative of `A f` -/

-- The continuous representative of `A f`.
noncomputable def adaptiveFun (f : Lp ℝ p unitMeasure) (x : ℝ) : ℝ :=
  gradientFun f x -
    (if 0 ≤ mcaFunctional f then 12 * mcaFunctional (gradient f) else 0) * (x - 1 / 2)

-- The representative of `A f` is continuous.
theorem continuous_adaptiveFun (f : Lp ℝ p unitMeasure) : Continuous (adaptiveFun f) :=
  (continuous_gradientFun (integrable_extend f)).sub (continuous_const.mul
    (continuous_id.sub continuous_const))

-- `adaptiveFun f` represents `A f`.
theorem coeFn_adaptiveOperator (f : Lp ℝ p unitMeasure) :
    adaptiveOperator f =ᵐ[unitMeasure] adaptiveFun f := by
  unfold adaptiveOperator adaptiveFun
  split_ifs with h
  · rw [projectedGradient_apply]
    filter_upwards [Lp.coeFn_sub (gradient f) ((12 * mcaFunctional (gradient f)) • centered),
      coeFn_gradient f, Lp.coeFn_smul (12 * mcaFunctional (gradient f))
        (centered : Lp ℝ p unitMeasure), coeFn_centered (p := p)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  · filter_upwards [coeFn_gradient f] with x h1
    rw [h1]
    ring

/-! ### Functions with linear primitives -/

-- If `∫₀ˣ f = c x` on `[0, 1]`, then `f = c` almost everywhere on `[0, 1]`.
theorem ae_eq_of_intervalIntegral_eq_mul {g : ℝ → ℝ} (hg : Integrable (extend g) volume) {c : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..x, extend g y = c * x) :
    g =ᵐ[unitMeasure] fun _ => c := by
  have hderiv := LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable
  rw [unitMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hderiv] with x hx hxI
  have h1 := hx 0
  have h2 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, extend g t) c x := by
    have hlin : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    exact h y (Ioo_subset_Icc_self hy)
  have := h1.unique h2
  simpa [extend, indicator_of_mem (Ioo_subset_Icc_self hxI)] using this

/-! ### Eigenvalues -/

-- **Eigenvectors of the constrained operator.** On `L^p[0, 1]`, `1 ≤ p ≤ ∞`, if `A f = λ f` with
-- `f ≠ 0`, then `λ = 0` and `f` is constant.
theorem eq_constLp_of_adaptiveOperator_eq {f : Lp ℝ p unitMeasure} {l : ℝ} (hf : f ≠ 0)
    (h : adaptiveOperator f = l • f) : l = 0 ∧ ∃ c, f = constLp c := by
  have hrep : ∀ᵐ x ∂unitMeasure, adaptiveFun f x = l * f x := by
    filter_upwards [coeFn_adaptiveOperator f, Lp.coeFn_smul l f] with x h1 h2
    rw [← h1, h, h2, Pi.smul_apply, smul_eq_mul]
  have he := integrable_extend f
  set κ := (if 0 ≤ mcaFunctional f then 12 * mcaFunctional (gradient f) else 0) with hκ
  by_cases hl : l = 0
  · refine ⟨hl, κ / 2, ?_⟩
    have hzero : adaptiveFun f =ᵐ[unitMeasure] fun _ => 0 := by
      filter_upwards [hrep] with x hx
      rw [hx, hl, zero_mul]
    have hEq : EqOn (adaptiveFun f) (fun _ => 0) (Icc 0 1) :=
      Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hzero (continuous_adaptiveFun f).continuousOn
        continuousOn_const
    have hG : ∀ x ∈ Icc (0 : ℝ) 1, gradientFun f x = κ * (x - 1 / 2) := fun x hx => by
      have := hEq hx
      simp only [adaptiveFun] at this
      rw [← hκ] at this
      linarith
    have hF1 : ∫ y in (0 : ℝ)..1, extend f y = κ / 2 := by
      have := hG 0 ⟨le_rfl, zero_le_one⟩
      rw [gradientFun_eq he] at this
      simp only [intervalIntegral.integral_same, mul_zero, zero_sub] at this
      linarith
    have hlin : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..x, extend f y = κ / 2 * x := fun x hx => by
      have := hG x hx
      rw [gradientFun_eq he, hF1] at this
      linarith
    refine Lp.ext ?_
    filter_upwards [ae_eq_of_intervalIntegral_eq_mul he hlin, coeFn_constLp (p := p) (κ / 2)]
      with x h1 h2
    rw [h1, h2]
  · exfalso
    -- `f` is bounded
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_adaptiveFun f).continuousOn (s := Icc (0 : ℝ) 1)
    have hfb : ∀ᵐ x ∂unitMeasure, ‖f x‖ ≤ |l⁻¹| * M := by
      filter_upwards [hrep, (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun x hx => hx)] with x hx hxI
      have : f x = l⁻¹ * adaptiveFun f x := by rw [hx]; field_simp
      rw [this, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x hxI) (abs_nonneg _)
    have hff : Integrable (fun x => f x * f x) unitMeasure :=
      (integrable_of_lp f).bdd_mul (Lp.aestronglyMeasurable f) hfb
    -- `∫ f A f = 0`
    have hw : κ * mcaFunctional f = 0 := by
      by_cases h0 : 0 ≤ mcaFunctional f
      · have h1 : mcaFunctional (adaptiveOperator f) = 0 := by
          rw [adaptiveOperator, ite_eq_left h0, mcaFunctional_projectedGradient]
        rw [h, map_smul, smul_eq_mul] at h1
        rw [(mul_eq_zero.1 h1).resolve_left hl, mul_zero]
      · rw [hκ, ite_eq_right h0, zero_mul]
    have hfA : ∫ x, f x * adaptiveFun f x ∂unitMeasure = 0 := by
      have hc : Integrable (fun x => f x * (x - 1 / 2)) unitMeasure := by
        simpa [mul_comm] using integrable_weight_mul (p := p)
          (continuous_id.sub continuous_const) f
      have hg : Integrable (fun x => f x * gradientFun f x) unitMeasure := by
        simpa [mul_comm] using (integrable_of_lp f).bdd_mul
          (continuous_gradientFun he).aestronglyMeasurable.restrict
          ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => by
            rw [Real.norm_eq_abs]; exact abs_gradientFun_le he hx))
      have : (fun x => f x * adaptiveFun f x) =
          fun x => f x * gradientFun f x - κ * (f x * (x - 1 / 2)) := by
        funext x; simp only [adaptiveFun, ← hκ]; ring
      rw [this, integral_sub hg (hc.const_mul κ), integral_mul_gradientFun, integral_const_mul]
      have hm : ∫ x, f x * (x - 1 / 2) ∂unitMeasure = mcaFunctional f := by
        rw [mcaFunctional, weightedIntegral_apply]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      rw [hm, hw, sub_zero]
    -- `∫ f A f = λ ∫ f²`
    have hfA' : ∫ x, f x * adaptiveFun f x ∂unitMeasure = l * ∫ x, f x * f x ∂unitMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hrep] with x hx
      rw [hx]; ring
    have hsq : ∫ x, f x * f x ∂unitMeasure = 0 := by
      have := hfA.symm.trans hfA'
      exact (mul_eq_zero.1 this.symm).resolve_left hl
    have hzero : (fun x => f x * f x) =ᵐ[unitMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) hff).1 hsq
    apply hf
    refine Lp.ext ?_
    filter_upwards [hzero, Lp.coeFn_zero ℝ p unitMeasure] with x hx h0
    rw [h0]
    exact mul_self_eq_zero.1 hx

/-! ### Stationary points -/

-- The constant `0` is the zero of `L^p[0, 1]`.
omit hp in
theorem constLp_zero : (constLp 0 : Lp ℝ p unitMeasure) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_constLp (p := p) 0, Lp.coeFn_zero ℝ p unitMeasure] with x h1 h2
  rw [h1, h2]; rfl

-- **Stationary points of the constrained adaptive dynamics.** On `L^p[0, 1]`, `1 ≤ p ≤ ∞`, the
-- solutions of `A f = 0` are exactly the constant functions.
theorem adaptiveOperator_eq_zero_iff (f : Lp ℝ p unitMeasure) :
    adaptiveOperator f = 0 ↔ ∃ c, f = constLp c := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact ⟨0, by rw [hf, constLp_zero]⟩
    · exact (eq_constLp_of_adaptiveOperator_eq hf (by rw [h, zero_smul])).2
  · rintro ⟨c, rfl⟩
    exact adaptiveOperator_const c

end Domains.Biology.Ecology.TeamGame
