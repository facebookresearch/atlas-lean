/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Dynamics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-time positivity of the constrained adaptive dynamics of the team game

An admissible continuous, or bounded measurable, strategy bounded below by `K > 0` stays, under
the constrained adaptive dynamics, an admissible strategy of the same class for a short time
(`exists_isContinuousStrategy_adaptiveSolution`, `exists_isBoundedStrategy_adaptiveSolution`).

## Implementation notes

* For a short time the solution is a single flow `t ↦ exp(t L) f₀`, with `L` the selection
  gradient or the projected gradient, and `exp(t L) f₀ - f₀ = L ∫₀ᵗ exp(s L) f₀ ds`.
* `L g` has a continuous representative bounded by `4 ‖g‖_p` on `[0, 1]`, so the solution is `f₀`
  plus a continuous function that is uniformly small for small `t`. This works in every `L^p`,
  `1 ≤ p ≤ ∞`, where the source works in `L^∞`.
* The two results are undocumented; the page theorem
  `Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` collects them.

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  Theorem 3.11.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.TeamGame

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-! ### A uniform bound on the operators -/

-- `u` has a continuous representative bounded by `C` on `[0, 1]`.
def HasBoundedRep (C : ℝ) (u : Lp ℝ p unitMeasure) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧ (∀ x ∈ Icc (0 : ℝ) 1, |r x| ≤ C) ∧
    (u : ℝ → ℝ) =ᵐ[unitMeasure] r

-- `∇E(g)` is continuous and bounded by `‖g‖_p` on `[0, 1]`.
theorem hasBoundedRep_gradient (g : Lp ℝ p unitMeasure) : HasBoundedRep ‖g‖ (gradient g) :=
  ⟨gradientFun g, continuous_gradientFun (integrable_extend g),
    fun _ hx => (abs_gradientFun_le (integrable_extend g) hx).trans (integral_abs_le_norm g),
    coeFn_gradient g⟩

-- `|w(∇E(g))| ≤ ‖g‖_p / 2`.
theorem abs_mcaFunctional_gradient_le (g : Lp ℝ p unitMeasure) :
    |mcaFunctional (gradient g)| ≤ 1 / 2 * ‖g‖ := by
  rw [mcaFunctional_gradient, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => (x - 1 / 2) * gradientFun g x) (a := 0) (b := 1) (C := 1 / 2 * ‖g‖)
    fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ?_ ((abs_gradientFun_le (integrable_extend g)
        (Ioc_subset_Icc_self hx)).trans (integral_abs_le_norm g)) (abs_nonneg _) (by norm_num)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  simpa using h

-- `A_c g` is continuous and bounded by `4 ‖g‖_p` on `[0, 1]`.
theorem hasBoundedRep_projectedGradient (g : Lp ℝ p unitMeasure) :
    HasBoundedRep (4 * ‖g‖) (projectedGradient g) := by
  refine ⟨fun x => gradientFun g x - 12 * mcaFunctional (gradient g) * (x - 1 / 2),
    (continuous_gradientFun (integrable_extend g)).sub (continuous_const.mul
      (continuous_id.sub continuous_const)), fun x hx => ?_, ?_⟩
  · have h1 := (abs_gradientFun_le (integrable_extend g) hx).trans (integral_abs_le_norm g)
    have h2 := abs_mcaFunctional_gradient_le g
    have h3 : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    calc |gradientFun g x - 12 * mcaFunctional (gradient g) * (x - 1 / 2)|
        ≤ |gradientFun g x| + 12 * |mcaFunctional (gradient g)| * |x - 1 / 2| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      _ ≤ ‖g‖ + 12 * (1 / 2 * ‖g‖) * (1 / 2) := by gcongr
      _ = 4 * ‖g‖ := by ring
  · rw [projectedGradient_apply]
    filter_upwards [Lp.coeFn_sub (gradient g) ((12 * mcaFunctional (gradient g)) • centered),
      coeFn_gradient g, Lp.coeFn_smul (12 * mcaFunctional (gradient g))
        (centered : Lp ℝ p unitMeasure), coeFn_centered (p := p)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]

/-! ### The solution is a single flow for a short time -/

-- For a short time the solution is the flow of one of the two operators.
theorem exists_eq_linearFlow (f₀ : Lp ℝ p unitMeasure) :
    ∃ L : Lp ℝ p unitMeasure →L[ℝ] Lp ℝ p unitMeasure,
      (∀ g, HasBoundedRep (4 * ‖g‖) (L g)) ∧ ∃ T > 0, ∀ t ∈ Icc 0 T,
        adaptiveSolution f₀ t = linearFlow L t f₀ := by
  have hgrad : ∀ g : Lp ℝ p unitMeasure, HasBoundedRep (4 * ‖g‖) (gradient g) := fun g => by
    obtain ⟨r, hr, hb, he⟩ := hasBoundedRep_gradient g
    exact ⟨r, hr, fun x hx => (hb x hx).trans (by linarith [norm_nonneg g]), he⟩
  by_cases hw0 : 0 ≤ mcaFunctional f₀
  · refine ⟨projectedGradient, hasBoundedRep_projectedGradient, 1, one_pos, fun t _ => ?_⟩
    simp [adaptiveSolution, hw0]
  push Not at hw0
  by_cases hne : (reachingTimes f₀).Nonempty
  · obtain ⟨hτ0, -, -⟩ := hittingTime_spec hw0 hne
    refine ⟨gradient, hgrad, hittingTime f₀, hτ0, fun t ht => ?_⟩
    simp [adaptiveSolution, not_le.2 hw0, hne, ht.2]
  · refine ⟨gradient, hgrad, 1, one_pos, fun t _ => ?_⟩
    simp [adaptiveSolution, not_le.2 hw0, hne]

-- Duhamel's formula for a flow.
theorem linearFlow_sub (L : Lp ℝ p unitMeasure →L[ℝ] Lp ℝ p unitMeasure)
    (f : Lp ℝ p unitMeasure) (t : ℝ) :
    linearFlow L t f - f = L (∫ s in (0 : ℝ)..t, linearFlow L s f) := by
  have hc := continuous_linearFlow L f
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hasDerivAt_linearFlow L f s) ((L.continuous.comp hc).intervalIntegrable _ _)
  rw [linearFlow_zero] at h
  rw [← h, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]

-- For a short time the solution is the initial value plus a uniformly small continuous function.
theorem exists_adaptiveSolution_ae_eq_add (f₀ : Lp ℝ p unitMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ r : ℝ → ℝ, Continuous r ∧ (∀ x ∈ Icc (0 : ℝ) 1, |r x| ≤ ε) ∧
      (adaptiveSolution f₀ t : ℝ → ℝ) =ᵐ[unitMeasure] fun x => f₀ x + r x := by
  obtain ⟨L, hL, T₁, hT₁, hsol⟩ := exists_eq_linearFlow f₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_linearFlow L f₀).continuousOn (s := Icc 0 T₁)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT₁.le⟩)
  refine ⟨min T₁ (ε / (4 * (M + 1))), lt_min hT₁ (by positivity), fun t ht => ?_⟩
  have htT : t ≤ T₁ := ht.2.trans (min_le_left _ _)
  have htε : t ≤ ε / (4 * (M + 1)) := ht.2.trans (min_le_right _ _)
  set g := ∫ s in (0 : ℝ)..t, linearFlow L s f₀
  have hg : ‖g‖ ≤ M * t := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => linearFlow L s f₀)
      (a := 0) (b := t) (C := M) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans htT⟩
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  obtain ⟨r, hr, hb, he⟩ := hL g
  refine ⟨r, hr, fun x hx => (hb x hx).trans ?_, ?_⟩
  · calc 4 * ‖g‖ ≤ 4 * (M * t) := by gcongr
      _ ≤ 4 * (M * (ε / (4 * (M + 1)))) := by gcongr
      _ = ε * (M / (M + 1)) := by field_simp
      _ ≤ ε * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε := mul_one ε
  · have heq : adaptiveSolution f₀ t = f₀ + L g := by
      rw [hsol t ⟨ht.1, htT⟩, ← linearFlow_sub, add_sub_cancel]
    rw [heq]
    filter_upwards [Lp.coeFn_add f₀ (L g), he] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-! ### Positivity -/

-- The excess of the mean competitive ability of the class of a strategy.
theorem mcaFunctional_eq_mcaExcess {f₀ : Lp ℝ p unitMeasure} {f : ℝ → ℝ}
    (hf : (f₀ : ℝ → ℝ) =ᵐ[unitMeasure] f) : mcaFunctional f₀ = mcaExcess f := by
  rw [mcaFunctional_apply, mcaExcess_congr hf]

-- The common part of the two positivity statements.
theorem exists_positive_rep {f₀ : Lp ℝ p unitMeasure} {f : ℝ → ℝ}
    (hf : (f₀ : ℝ → ℝ) =ᵐ[unitMeasure] f) (hw : mcaExcess f ≤ 0) {K : ℝ} (hK : 0 < K)
    (hfK : ∀ x ∈ Icc (0 : ℝ) 1, K ≤ f x) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ r : ℝ → ℝ, Continuous r ∧ (∀ x ∈ Icc (0 : ℝ) 1, |r x| ≤ K / 2) ∧
      (adaptiveSolution f₀ t : ℝ → ℝ) =ᵐ[unitMeasure] (fun x => f x + r x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, K / 2 ≤ f x + r x) ∧ mcaExcess (fun x => f x + r x) ≤ 0 := by
  have hw' : mcaFunctional f₀ ≤ 0 := by rwa [mcaFunctional_eq_mcaExcess hf]
  obtain ⟨T, hT, h⟩ := exists_adaptiveSolution_ae_eq_add f₀ (half_pos hK)
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨r, hr, hb, he⟩ := h t ht
  have he' : (adaptiveSolution f₀ t : ℝ → ℝ) =ᵐ[unitMeasure] fun x => f x + r x := by
    filter_upwards [he, hf] with x h1 h2
    rw [h1, h2]
  refine ⟨r, hr, hb, he', fun x hx => ?_, ?_⟩
  · have := hfK x hx
    have := (abs_le.1 (hb x hx)).1
    linarith
  · rw [← mcaFunctional_eq_mcaExcess he']
    exact mcaFunctional_adaptiveSolution_le hw' ht.1

-- A function bounded below by `K / 2 > 0` on `[0, 1]` has positive integral.
theorem intervalIntegral_pos_of_ge {h : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hi : IntervalIntegrable h volume 0 1) (hh : ∀ x ∈ Icc (0 : ℝ) 1, K / 2 ≤ h x) :
    0 < ∫ x in (0 : ℝ)..1, h x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun x hx => lt_of_lt_of_le (half_pos hK) (hh x (Ioo_subset_Icc_self hx))) zero_lt_one

-- **Short-time positivity, continuous strategies.** For `1 ≤ p ≤ ∞`, if `f₀` is an admissible
-- continuous strategy with `f₀ ≥ K > 0` on `[0, 1]`, then for some `T > 0` the solution of the
-- constrained adaptive dynamics from the class of `f₀` in `L^p[0, 1]` is, at every `t ∈ [0, T]`,
-- the
-- class of an admissible continuous strategy.
theorem exists_isContinuousStrategy_adaptiveSolution {f₀ : Lp ℝ p unitMeasure} {f : ℝ → ℝ}
    (hf : IsContinuousStrategy f) (hf₀ : (f₀ : ℝ → ℝ) =ᵐ[unitMeasure] f) {K : ℝ} (hK : 0 < K)
    (hfK : ∀ x ∈ Icc (0 : ℝ) 1, K ≤ f x) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ h : ℝ → ℝ, IsContinuousStrategy h ∧
      (adaptiveSolution f₀ t : ℝ → ℝ) =ᵐ[unitMeasure] h := by
  obtain ⟨hc, -, hpos, hmca⟩ := hf
  have hfi : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have hw : mcaExcess f ≤ 0 := (meanAbility_le_iff hfi hpos).1 hmca
  obtain ⟨T, hT, h⟩ := exists_positive_rep hf₀ hw hK hfK
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨r, hr, -, he, hge, hw'⟩ := h t ht
  have hcont : ContinuousOn (fun x => f x + r x) (Icc 0 1) := hc.add hr.continuousOn
  have hi : IntervalIntegrable (fun x => f x + r x) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hpos' := intervalIntegral_pos_of_ge hK hi hge
  exact ⟨_, ⟨hcont, fun x hx => (half_pos hK).le.trans (hge x hx), hpos',
    (meanAbility_le_iff hi hpos').2 hw'⟩, he⟩

-- **Short-time positivity, bounded measurable strategies.** For `1 ≤ p ≤ ∞`, if `f₀` is an
-- admissible bounded measurable strategy with `f₀ ≥ K > 0` on `[0, 1]`, then for some `T > 0` the
-- solution of the constrained adaptive dynamics from the class of `f₀` in `L^p[0, 1]` is, at every
-- `t ∈ [0, T]`, the class of an admissible bounded measurable strategy.
theorem exists_isBoundedStrategy_adaptiveSolution {f₀ : Lp ℝ p unitMeasure} {f : ℝ → ℝ}
    (hf : IsBoundedStrategy f) (hf₀ : (f₀ : ℝ → ℝ) =ᵐ[unitMeasure] f) {K : ℝ} (hK : 0 < K)
    (hfK : ∀ x ∈ Icc (0 : ℝ) 1, K ≤ f x) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ h : ℝ → ℝ, IsBoundedStrategy h ∧
      (adaptiveSolution f₀ t : ℝ → ℝ) =ᵐ[unitMeasure] h := by
  obtain ⟨hm, ⟨C, hC⟩, -, hpos, hmca⟩ := hf
  have hfi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx))
  have hw : mcaExcess f ≤ 0 := (meanAbility_le_iff hfi hpos).1 hmca
  obtain ⟨T, hT, h⟩ := exists_positive_rep hf₀ hw hK hfK
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨r, hr, hb, he, hge, hw'⟩ := h t ht
  have hri : IntervalIntegrable r volume 0 1 := hr.intervalIntegrable _ _
  have hi : IntervalIntegrable (fun x => f x + r x) volume 0 1 := hfi.add hri
  have hpos' := intervalIntegral_pos_of_ge hK hi hge
  refine ⟨_, ⟨hm.add hr.measurable, ⟨C + K / 2, fun x hx => (abs_add_le _ _).trans
    (add_le_add (hC x hx) (hb x hx))⟩, fun x hx => (half_pos hK).le.trans (hge x hx), hpos',
    (meanAbility_le_iff hi hpos').2 hw'⟩, he⟩

end Domains.Biology.Ecology.TeamGame
