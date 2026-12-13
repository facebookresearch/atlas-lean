/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Extr
public import MathlibExt.MeasureTheory.Integral.SignedMonotoneConvergence
public import MathlibExt.Probability.Quantile
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.Convex.ConvexFermat

/-!
# Elicitable functionals

Scoring functions, strictly consistent and order-sensitive scoring functions, elicitable
functionals and identification functions, after Steinwart, Pasin, Williamson and Zhang: a real
functional `T` on a set of distributions is elicitable when some scoring function `S` has `T P` as
the unique minimizer of the expected score `t ↦ E_P S(t, Y)` for every distribution `P` of the set.
The squared loss elicits the mean on the distributions with finite second moment, and the pinball
loss is minimized exactly at the quantiles of a distribution with finite first moment. Elicitable
functionals have convex level sets.

## Main definitions

* `elicitableFunctionals`: the notions above for a measurable space of observations, with the two
  examples.

## Main results

* `convex_levelSets_of_elicitable`: on a set of distributions closed under mixtures, every level
  set of an elicitable functional is closed under mixtures.

## Implementation notes

* A scoring function, an identification function and a functional are maps `S V : ℝ → Y → ℝ` and
  `T : Measure Y → ℝ`, on a set `C : Set (Measure Y)` of measures; only their values at the
  allowed predictions `t ∈ A`, at the measures of `C`, and, for `V`, at the interior points of the
  image of `T` count. The definitions take any set `A` of predictions and any set of measures; the
  source's are an interval and a set of probability measures.
* The expected score `expectedScore P S t` is an extended real: the integral of the positive part
  of `S t` minus that of its negative part, as in `MeasureTheory.HasExtendedLebesgueIntegral`.
  It exists when `S t` is measurable and one of the two integrals is finite; when both are
  infinite, the difference is `⊥` by `EReal`'s convention, a case scoring functions exclude.
* A mixture `α P + (1 - α) Q` is `ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q`.
* The page states all these notions and the examples, so `elicitableFunctionals` bundles them,
  pinning each notion to its helper by an equation; `ElicitationNotions` and the other
  definitions are helpers, with `--` comments and `@[nolint docBlame]`.

## References

* I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, *Elicitation and identification of
  properties*, Proceedings of the 27th Conference on Learning Theory, PMLR 35 (2014), 482–526,
  Sections 2, 3 and 5 and Appendix B.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.Elicitation

universe u

variable {Y : Type u} [MeasurableSpace Y]

-- The expected score `E_P S(t, Y)`: the integral of the positive part of `S t` minus that of its
-- negative part, an extended real.
@[nolint docBlame]
noncomputable def expectedScore (P : Measure Y) (S : ℝ → Y → ℝ) (t : ℝ) : EReal :=
  (∫⁻ y, (S t y : EReal).toENNReal ∂P : ℝ≥0∞) -
    ((∫⁻ y, (-(S t y : EReal)).toENNReal ∂P : ℝ≥0∞) : EReal)

-- A `C`-scoring function with predictions in `A`: the expected score exists for every `t ∈ A`
-- and `P ∈ C`.
@[nolint docBlame]
def IsScoringFunction (C : Set (Measure Y)) (A : Set ℝ) (S : ℝ → Y → ℝ) : Prop :=
  ∀ t ∈ A, ∀ P ∈ C,
    HasExtendedLebesgueIntegral (fun y ↦ (S t y : EReal)) (expectedScore P S t) P

-- `S` is strictly `C`-consistent for `T`: for every `P ∈ C`, `T P` is the unique minimizer over
-- `A` of the expected score.
@[nolint docBlame]
def IsStrictlyConsistent (C : Set (Measure Y)) (A : Set ℝ) (T : Measure Y → ℝ)
    (S : ℝ → Y → ℝ) : Prop :=
  ∀ P ∈ C, ∀ t, (t ∈ A ∧ IsMinOn (expectedScore P S) A t) ↔ t = T P

-- `S` is `C`-order sensitive for `T`: predictions further from `T P` on the same side have larger
-- expected scores.
@[nolint docBlame]
def IsOrderSensitive (C : Set (Measure Y)) (A : Set ℝ) (T : Measure Y → ℝ)
    (S : ℝ → Y → ℝ) : Prop :=
  ∀ P ∈ C, ∀ t₁ ∈ A, ∀ t₂ ∈ A, t₂ < t₁ ∧ t₁ ≤ T P ∨ T P ≤ t₁ ∧ t₁ < t₂ →
    expectedScore P S t₁ < expectedScore P S t₂

-- `T` is elicitable: it has a strictly `C`-consistent `C`-scoring function.
@[nolint docBlame]
def IsElicitable (C : Set (Measure Y)) (A : Set ℝ) (T : Measure Y → ℝ) : Prop :=
  ∃ S, IsScoringFunction C A S ∧ IsStrictlyConsistent C A T S

-- `V` is a `C`-identification function for `T`: outside a Lebesgue-null set `N`, at every interior
-- point `t` of the image of `T`, `V t` is integrable and its integral vanishes exactly at `T P`.
@[nolint docBlame]
def IsIdentificationFunction (C : Set (Measure Y)) (T : Measure Y → ℝ) (V : ℝ → Y → ℝ) :
    Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∈ interior (T '' C) \ N, ∀ P ∈ C,
    Integrable (V t) P ∧ (∫ y, V t y ∂P = 0 ↔ t = T P)

-- An oriented `C`-identification function for `T`: moreover the integral is positive exactly
-- above `T P`.
@[nolint docBlame]
def IsOrientedIdentificationFunction (C : Set (Measure Y)) (T : Measure Y → ℝ)
    (V : ℝ → Y → ℝ) : Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∈ interior (T '' C) \ N, ∀ P ∈ C,
    Integrable (V t) P ∧ (∫ y, V t y ∂P = 0 ↔ t = T P) ∧ (0 < ∫ y, V t y ∂P ↔ T P < t)

-- `T` is identifiable: it has a `C`-identification function.
@[nolint docBlame]
def IsIdentifiable (C : Set (Measure Y)) (T : Measure Y → ℝ) : Prop :=
  ∃ V, IsIdentificationFunction C T V

-- Helper: the notions of elicitation for the measurable space `Y` of observations.
@[nolint docBlame]
structure ElicitationNotions (Y : Type u) [MeasurableSpace Y] where
  expectedScore : Measure Y → (ℝ → Y → ℝ) → ℝ → EReal
  isScoringFunction : Set (Measure Y) → Set ℝ → (ℝ → Y → ℝ) → Prop
  isStrictlyConsistent : Set (Measure Y) → Set ℝ → (Measure Y → ℝ) → (ℝ → Y → ℝ) → Prop
  isOrderSensitive : Set (Measure Y) → Set ℝ → (Measure Y → ℝ) → (ℝ → Y → ℝ) → Prop
  isElicitable : Set (Measure Y) → Set ℝ → (Measure Y → ℝ) → Prop
  isIdentificationFunction : Set (Measure Y) → (Measure Y → ℝ) → (ℝ → Y → ℝ) → Prop
  isOrientedIdentificationFunction : Set (Measure Y) → (Measure Y → ℝ) → (ℝ → Y → ℝ) → Prop
  isIdentifiable : Set (Measure Y) → (Measure Y → ℝ) → Prop

attribute [nolint docBlame] ElicitationNotions.expectedScore ElicitationNotions.isScoringFunction
  ElicitationNotions.isStrictlyConsistent ElicitationNotions.isOrderSensitive
  ElicitationNotions.isElicitable ElicitationNotions.isIdentificationFunction
  ElicitationNotions.isOrientedIdentificationFunction ElicitationNotions.isIdentifiable

end ProbabilityTheory.Elicitation

end

namespace ProbabilityTheory.Elicitation

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u

variable {Y : Type u} [MeasurableSpace Y]

private theorem isStrictlyConsistent_of_isOrderSensitive {C : Set (Measure Y)} {A : Set ℝ}
    {T : Measure Y → ℝ} {S : ℝ → Y → ℝ} (hA : T '' C ⊆ A) (h : IsOrderSensitive C A T S) :
    IsStrictlyConsistent C A T S := by
  intro P hP t
  have hTA : T P ∈ A := hA ⟨P, hP, rfl⟩
  constructor
  · rintro ⟨ht, hmin⟩
    by_contra hne
    have hle := isMinOn_iff.mp hmin (T P) hTA
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h P hP (T P) hTA t ht (Or.inl ⟨hlt, le_rfl⟩)).not_ge hle
    · exact (h P hP (T P) hTA t ht (Or.inr ⟨le_rfl, hgt⟩)).not_ge hle
  · rintro rfl
    refine ⟨hTA, isMinOn_iff.mpr fun s hs ↦ ?_⟩
    rcases lt_trichotomy s (T P) with hlt | heq | hgt
    · exact (h P hP (T P) hTA s hs (Or.inl ⟨hlt, le_rfl⟩)).le
    · rw [heq]
    · exact (h P hP (T P) hTA s hs (Or.inr ⟨le_rfl, hgt⟩)).le

private theorem expectedScore_eq_integral {P : Measure Y} {S : ℝ → Y → ℝ} {t : ℝ}
    (hm : Measurable (S t)) (hi : Integrable (S t) P) :
    expectedScore P S t = ((∫ y, S t y ∂P : ℝ) : EReal) :=
  (hasExtendedLebesgueIntegral_of_integrable hm hi).2.2.symm

private theorem hasExtendedLebesgueIntegral_expectedScore {P : Measure Y} {S : ℝ → Y → ℝ}
    {t : ℝ} (hm : Measurable (S t)) (hi : Integrable (S t) P) :
    HasExtendedLebesgueIntegral (fun y ↦ (S t y : EReal)) (expectedScore P S t) P := by
  rw [expectedScore_eq_integral hm hi]
  exact hasExtendedLebesgueIntegral_of_integrable hm hi

/-! ### The mean -/

private theorem mean_firstOrder {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp (fun y : ℝ ↦ y) 2 P) (t : ℝ) :
    (0 : ℝ →L[ℝ] ℝ) ∈ MetaMathlibExt.convexSubdifferential
        (expectedScore P (fun t y ↦ (y - t) ^ 2)) t ↔ t = ∫ y, y ∂P := by
  have hmeas : ∀ t : ℝ, Measurable (fun y : ℝ ↦ (y - t) ^ 2) :=
    fun t ↦ (measurable_id.sub_const t).pow_const 2
  have hy : Integrable (fun y : ℝ ↦ y) P := h2.integrable one_le_two
  have hy2 : Integrable (fun y : ℝ ↦ y ^ 2) P := h2.integrable_sq
  set m := ∫ y, y ∂P
  have hE : ∀ s, expectedScore P (fun t y ↦ (y - t) ^ 2) s =
      ((∫ y, y ^ 2 ∂P - 2 * s * m + s ^ 2 : ℝ) : EReal) := by
    intro s
    rw [expectedScore_eq_integral (hmeas s) (h2.sub (memLp_const s)).integrable_sq]
    congr 1
    have : (fun y : ℝ ↦ (y - s) ^ 2) = fun y ↦ (y ^ 2 - 2 * s * y) + s ^ 2 := by
      funext y
      ring
    have hlin : Integrable (fun y : ℝ ↦ y ^ 2 - 2 * s * y) P := hy2.sub (hy.const_mul (2 * s))
    rw [this, integral_add hlin (integrable_const _), integral_sub hy2 (hy.const_mul (2 * s)),
      integral_const_mul, integral_const]
    simp [m]
  rw [MetaMathlibExt.mem_convexSubdifferential_iff]
  simp only [hE, zero_apply, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff, ne_eq,
    EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  constructor
  · intro h
    have := h m
    nlinarith [sq_nonneg (t - m)]
  · intro ht y
    rw [ht]
    nlinarith [sq_nonneg (y - m)]

private theorem mean_spec :
    IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P} univ
        (fun t y ↦ (y - t) ^ 2) ∧
      IsStrictlyConsistent {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P}
        univ (fun P ↦ ∫ y, y ∂P) (fun t y ↦ (y - t) ^ 2) := by
  have hmeas : ∀ t : ℝ, Measurable (fun y : ℝ ↦ (y - t) ^ 2) :=
    fun t ↦ (measurable_id.sub_const t).pow_const 2
  refine ⟨fun t _ P hP ↦ ?_, ?_⟩
  · have := hP.1
    have hi : Integrable (fun y : ℝ ↦ (y - t) ^ 2) P := (hP.2.sub (memLp_const t)).integrable_sq
    exact hasExtendedLebesgueIntegral_expectedScore (S := fun t y ↦ (y - t) ^ 2) (hmeas t) hi
  rintro P ⟨hprob, h2⟩ t
  have hfin : expectedScore P (fun t y ↦ (y - t) ^ 2) t =
      ((∫ y, (y - t) ^ 2 ∂P : ℝ) : EReal) :=
    expectedScore_eq_integral (hmeas t) (h2.sub (memLp_const t)).integrable_sq
  rw [← mean_firstOrder h2 t, ← MetaMathlibExt.isMinOn_univ_iff_zero_mem_convexSubdifferential
    (by rw [hfin]; exact EReal.coe_ne_bot _) (by rw [hfin]; exact EReal.coe_ne_top _)]
  simp

/-! ### Quantiles and the pinball loss -/

private theorem pinball_of_le {τ t y : ℝ} (h : t ≤ y) :
    τ * (y - t)⁺ + (1 - τ) * (y - t)⁻ = τ * (y - t) := by
  rw [posPart_eq_self.mpr (sub_nonneg.mpr h), negPart_eq_zero.mpr (sub_nonneg.mpr h)]
  ring

private theorem pinball_of_ge {τ t y : ℝ} (h : y ≤ t) :
    τ * (y - t)⁺ + (1 - τ) * (y - t)⁻ = (1 - τ) * (t - y) := by
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), negPart_eq_neg.mpr (sub_nonpos.mpr h)]
  ring

private theorem continuous_pinball (τ t : ℝ) :
    Continuous (fun y : ℝ ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) := by
  fun_prop

private theorem integrable_pinball {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable (fun y : ℝ ↦ y) P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun y : ℝ ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) P := by
  have hg : Integrable (fun y : ℝ ↦ |y| + |t|) P := hP.abs.add (integrable_const |t|)
  refine Integrable.mono' hg (continuous_pinball τ t).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_total t y with h | h
  · rw [pinball_of_le h, abs_of_nonneg (mul_nonneg hτ.1 (sub_nonneg.mpr h))]
    nlinarith [le_abs_self y, neg_abs_le t, mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr h)]
  · rw [pinball_of_ge h, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr h))]
    nlinarith [neg_abs_le y, le_abs_self t, mul_nonneg hτ.1 (sub_nonneg.mpr h)]

private theorem pinball_sub_ge {τ t s y : ℝ} (hts : t < s) :
    (s - t) * ((Iic t).indicator 1 y - τ) ≤
      (τ * (y - s)⁺ + (1 - τ) * (y - s)⁻) - (τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) := by
  rcases le_or_gt y t with hyt | hty
  · rw [indicator_of_mem (mem_Iic.mpr hyt), Pi.one_apply, pinball_of_ge (hyt.trans hts.le),
      pinball_of_ge hyt]
    nlinarith
  · rw [indicator_of_notMem (notMem_Iic.mpr hty)]
    rcases le_total y s with hys | hsy
    · rw [pinball_of_ge hys, pinball_of_le hty.le]
      nlinarith
    · rw [pinball_of_le hsy, pinball_of_le hty.le]
      nlinarith

private theorem pinball_sub_le {τ t s y : ℝ} (hts : t < s) :
    (τ * (y - s)⁺ + (1 - τ) * (y - s)⁻) - (τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) ≤
      (s - t) * ((Iio s).indicator 1 y - τ) := by
  rcases lt_or_ge y s with hys | hsy
  · rw [indicator_of_mem (mem_Iio.mpr hys), Pi.one_apply, pinball_of_ge hys.le]
    rcases le_total y t with hyt | hty
    · rw [pinball_of_ge hyt]
      nlinarith
    · rw [pinball_of_le hty]
      nlinarith
  · rw [indicator_of_notMem (notMem_Iio.mpr hsy), pinball_of_le hsy,
      pinball_of_le (hts.le.trans hsy)]
    nlinarith

private theorem measureReal_Iio_eq_leftLim (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ) :
    P.real (Iio t) = Function.leftLim (cdf P) t := by
  have h := (cdf P).measure_Iio (tendsto_cdf_atBot P) t
  rw [measure_cdf, sub_zero] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal]
  exact (cdf_nonneg P (t - 1)).trans ((monotone_cdf P).le_leftLim (by linarith))

private theorem exists_gt_measureReal_Iic_lt {P : Measure ℝ} [IsProbabilityMeasure P]
    {t τ : ℝ} (h : P.real (Iic t) < τ) : ∃ s, t < s ∧ P.real (Iic s) < τ := by
  rw [← cdf_eq_real] at h
  have hc : Tendsto (cdf P) (𝓝[>] t) (𝓝 (cdf P t)) :=
    ((cdf P).right_continuous t).mono Ioi_subset_Ici_self
  obtain ⟨s, hs, hts⟩ := ((hc.eventually_lt_const h).and self_mem_nhdsWithin).exists
  exact ⟨s, hts, by rwa [← cdf_eq_real]⟩

private theorem exists_lt_lt_measureReal_Iic {P : Measure ℝ} [IsProbabilityMeasure P]
    {t τ : ℝ} (h : τ < P.real (Iio t)) : ∃ s, s < t ∧ τ < P.real (Iic s) := by
  rw [measureReal_Iio_eq_leftLim] at h
  have hc := (monotone_cdf P).tendsto_leftLim t
  obtain ⟨s, hs, hst⟩ := ((hc.eventually_const_lt h).and self_mem_nhdsWithin).exists
  exact ⟨s, hst, by rwa [← cdf_eq_real]⟩

private theorem pinball_firstOrder {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable (fun y : ℝ ↦ y) P) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (0 : ℝ →L[ℝ] ℝ) ∈ MetaMathlibExt.convexSubdifferential
        (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) t ↔
      P.real (Iio t) ≤ τ ∧ τ ≤ P.real (Iic t) := by
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  set g : ℝ → ℝ := fun t ↦ ∫ y, τ * (y - t)⁺ + (1 - τ) * (y - t)⁻ ∂P with hg
  have hE : ∀ t, expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) t =
      (g t : EReal) :=
    fun t ↦ expectedScore_eq_integral (continuous_pinball τ t).measurable
      (integrable_pinball hP hτ' t)
  have hind : ∀ (s : Set ℝ), MeasurableSet s → ∀ c : ℝ,
      ∫ y, c * (s.indicator 1 y - τ) ∂P = c * (P.real s - τ) := by
    intro s hs c
    have hi : Integrable (s.indicator (1 : ℝ → ℝ)) P := (integrable_const (1 : ℝ)).indicator hs
    rw [integral_const_mul, integral_sub hi (integrable_const τ), integral_indicator_one hs,
      integral_const]
    simp
  have hL : ∀ a b, a < b → (b - a) * (P.real (Iic a) - τ) ≤ g b - g a := by
    intro a b hab
    rw [← hind _ measurableSet_Iic, hg, ← integral_sub (integrable_pinball hP hτ' b)
      (integrable_pinball hP hτ' a)]
    exact integral_mono (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub
      (integrable_const τ) |>.const_mul _) ((integrable_pinball hP hτ' b).sub
      (integrable_pinball hP hτ' a)) fun y ↦ pinball_sub_ge hab
  have hU : ∀ a b, a < b → g b - g a ≤ (b - a) * (P.real (Iio b) - τ) := by
    intro a b hab
    rw [← hind _ measurableSet_Iio, hg, ← integral_sub (integrable_pinball hP hτ' b)
      (integrable_pinball hP hτ' a)]
    exact integral_mono ((integrable_pinball hP hτ' b).sub (integrable_pinball hP hτ' a))
      (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).sub
      (integrable_const τ) |>.const_mul _) fun y ↦ pinball_sub_le hab
  rw [MetaMathlibExt.mem_convexSubdifferential_iff]
  simp only [hE, zero_apply, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff, ne_eq,
    EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  constructor
  · intro hmin
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨s, hst, hs⟩ := exists_lt_lt_measureReal_Iic hlt
      have h1 := hL s t hst
      have h2 := hmin s
      nlinarith
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨s, hts, hs⟩ := exists_gt_measureReal_Iic_lt hlt
      have h1 := hU t s hts
      have h2 : P.real (Iio s) ≤ P.real (Iic s) := measureReal_mono Iio_subset_Iic_self
      have h3 := hmin s
      nlinarith
  · rintro ⟨h1, h2⟩ s
    rcases lt_trichotomy t s with hts | rfl | hst
    · have := hL t s hts
      nlinarith
    · exact le_rfl
    · have := hU s t hst
      nlinarith

private theorem quantile_spec {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P} univ
        (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) ∧
      ∀ P ∈ {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P},
        (∀ t, IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ t ↔
          P.real (Iio t) ≤ τ ∧ τ ≤ P.real (Iic t)) ∧
        IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ
          (cdfQuantile P τ) := by
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  refine ⟨fun t _ P hP ↦ ?_, ?_⟩
  · have := hP.1
    exact hasExtendedLebesgueIntegral_expectedScore
      (S := fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) (continuous_pinball τ t).measurable
      (integrable_pinball hP.2 hτ' t)
  rintro P ⟨hprob, hP⟩
  have hiff : ∀ t,
      IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ t ↔
        P.real (Iio t) ≤ τ ∧ τ ≤ P.real (Iic t) := by
    intro t
    have hfin := expectedScore_eq_integral (P := P)
      (S := fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) (t := t)
      (continuous_pinball τ t).measurable (integrable_pinball hP hτ' t)
    rw [MetaMathlibExt.isMinOn_univ_iff_zero_mem_convexSubdifferential
      (by rw [hfin]; exact EReal.coe_ne_bot _) (by rw [hfin]; exact EReal.coe_ne_top _),
      pinball_firstOrder hP hτ t]
  refine ⟨hiff, (hiff _).mpr ⟨?_, ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hτs⟩ := exists_lt_lt_measureReal_Iic hlt
    rw [← cdf_eq_real] at hτs
    exact hs.not_ge ((cdfQuantile_le_iff P hτ).mpr hτs.le)
  · rw [← cdf_eq_real]
    exact cdfQuantile_mem P hτ

/-! ### Mixtures -/

private theorem ereal_mixture {a b p₁ n₁ p₂ n₂ : ℝ≥0∞} (ha : 0 < a) (ha' : a ≠ ⊤) (hb : 0 < b)
    (hb' : b ≠ ⊤) (h : a * p₁ + b * p₂ ≠ ⊤ ∨ a * n₁ + b * n₂ ≠ ⊤) :
    ((a * p₁ + b * p₂ : ℝ≥0∞) : EReal) - ((a * n₁ + b * n₂ : ℝ≥0∞) : EReal) =
      (a : EReal) * ((p₁ : EReal) - (n₁ : EReal)) +
        (b : EReal) * ((p₂ : EReal) - (n₂ : EReal)) := by
  have key : ∀ x : ℝ≥0∞, x ≠ ⊤ → (x : EReal) = ((x.toReal : ℝ) : EReal) :=
    fun x hx ↦ (EReal.coe_ennreal_toReal hx).symm
  have side : ∀ {c d x y : ℝ≥0∞}, 0 < c → 0 < d → c * x + d * y ≠ ⊤ → x ≠ ⊤ ∧ y ≠ ⊤ := by
    intro c d x y hc hd hxy
    rw [ENNReal.add_ne_top] at hxy
    refine ⟨fun hx ↦ hxy.1 ?_, fun hy ↦ hxy.2 ?_⟩
    · rw [hx, ENNReal.mul_top hc.ne']
    · rw [hy, ENNReal.mul_top hd.ne']
  have fin : ∀ (h1 : p₁ ≠ ⊤) (h2 : p₂ ≠ ⊤) (h3 : n₁ ≠ ⊤) (h4 : n₂ ≠ ⊤),
      ((a * p₁ + b * p₂ : ℝ≥0∞) : EReal) - ((a * n₁ + b * n₂ : ℝ≥0∞) : EReal) =
        (a : EReal) * ((p₁ : EReal) - (n₁ : EReal)) +
          (b : EReal) * ((p₂ : EReal) - (n₂ : EReal)) := by
    intro h1 h2 h3 h4
    have hP : a * p₁ + b * p₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha' h1, ENNReal.mul_ne_top hb' h2⟩
    have hN : a * n₁ + b * n₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha' h3, ENNReal.mul_ne_top hb' h4⟩
    rw [key _ hP, key _ hN, key a ha', key b hb', key p₁ h1, key n₁ h3, key p₂ h2, key n₂ h4,
      ENNReal.toReal_add (ENNReal.mul_ne_top ha' h1) (ENNReal.mul_ne_top hb' h2),
      ENNReal.toReal_add (ENNReal.mul_ne_top ha' h3) (ENNReal.mul_ne_top hb' h4),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    ring
  have ha0 : (0 : EReal) < a := EReal.coe_ennreal_pos.mpr ha
  have hb0 : (0 : EReal) < b := EReal.coe_ennreal_pos.mpr hb
  rcases h with hp | hn
  · obtain ⟨h1, h2⟩ := side ha hb hp
    by_cases h3 : n₁ = ⊤
    · have hN : a * n₁ + b * n₂ = ⊤ := by rw [h3, ENNReal.mul_top ha.ne', top_add]
      rw [hN, h3, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top, EReal.mul_bot_of_pos ha0,
        EReal.bot_add]
    by_cases h4 : n₂ = ⊤
    · have hN : a * n₁ + b * n₂ = ⊤ := by rw [h4, ENNReal.mul_top hb.ne', add_top]
      rw [hN, h4, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top, EReal.mul_bot_of_pos hb0,
        EReal.add_bot]
    exact fin h1 h2 h3 h4
  · obtain ⟨h3, h4⟩ := side ha hb hn
    have hN : ((a * n₁ + b * n₂ : ℝ≥0∞) : EReal) ≠ ⊤ := by
      rw [Ne, EReal.coe_ennreal_eq_top_iff]
      exact hn
    by_cases h1 : p₁ = ⊤
    · have hP : a * p₁ + b * p₂ = ⊤ := by rw [h1, ENNReal.mul_top ha.ne', top_add]
      have hne : (b : EReal) * ((p₂ : EReal) - (n₂ : EReal)) ≠ ⊥ := by
        by_cases h2 : p₂ = ⊤
        · rw [h2, EReal.coe_ennreal_top,
            EReal.top_sub (by rw [Ne, EReal.coe_ennreal_eq_top_iff]; exact h4),
            EReal.mul_top_of_pos hb0]
          exact top_ne_bot
        · rw [key b hb', key p₂ h2, key n₂ h4, ← EReal.coe_sub, ← EReal.coe_mul]
          exact EReal.coe_ne_bot _
      rw [hP, h1, EReal.coe_ennreal_top, EReal.top_sub hN,
        EReal.top_sub (by rw [Ne, EReal.coe_ennreal_eq_top_iff]; exact h3),
        EReal.mul_top_of_pos ha0, EReal.top_add_of_ne_bot hne]
    by_cases h2 : p₂ = ⊤
    · have hP : a * p₁ + b * p₂ = ⊤ := by rw [h2, ENNReal.mul_top hb.ne', add_top]
      have hne : (a : EReal) * ((p₁ : EReal) - (n₁ : EReal)) ≠ ⊥ := by
        rw [key a ha', key p₁ h1, key n₁ h3, ← EReal.coe_sub, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      rw [hP, h2, EReal.coe_ennreal_top, EReal.top_sub hN,
        EReal.top_sub (by rw [Ne, EReal.coe_ennreal_eq_top_iff]; exact h4),
        EReal.mul_top_of_pos hb0, EReal.add_top_of_ne_bot hne]
    exact fin h1 h2 h3 h4

private theorem lintegral_mixture (P Q : Measure Y) (a b : ℝ≥0∞) (f : Y → ℝ≥0∞) :
    ∫⁻ y, f y ∂(a • P + b • Q) = a * ∫⁻ y, f y ∂P + b * ∫⁻ y, f y ∂Q := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]

private theorem expectedScore_mixture {P Q : Measure Y} {a b : ℝ≥0∞} (ha : 0 < a) (ha' : a ≠ ⊤)
    (hb : 0 < b) (hb' : b ≠ ⊤) {S : ℝ → Y → ℝ} {t : ℝ}
    (h : HasExtendedLebesgueIntegral (fun y ↦ (S t y : EReal)) (expectedScore (a • P + b • Q) S t)
      (a • P + b • Q)) :
    expectedScore (a • P + b • Q) S t =
      (a : EReal) * expectedScore P S t + (b : EReal) * expectedScore Q S t := by
  have h2 := h.2.1
  simp only [lintegral_mixture] at h2
  unfold expectedScore
  rw [lintegral_mixture, lintegral_mixture]
  exact ereal_mixture ha ha' hb hb' h2

private theorem mixture_eq_of_isElicitable {C : Set (Measure Y)} {A : Set ℝ}
    {T : Measure Y → ℝ}
    (hC : ∀ P ∈ C, ∀ Q ∈ C, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q ∈ C)
    (hT : IsElicitable C A T) :
    ∀ P ∈ C, ∀ Q ∈ C, T P = T Q → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      T (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) = T P := by
  obtain ⟨S, hS, hcons⟩ := hT
  intro P hP Q hQ hPQ α h0 h1
  rcases h0.eq_or_lt with rfl | h0'
  · simp [hPQ]
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  have hM := hC P hP Q hQ α h0 h1
  have ha : 0 < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr h0'
  have hb : 0 < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨hTA, hminP⟩ := (hcons P hP (T P)).mpr rfl
  have hminQ := ((hcons Q hQ (T Q)).mpr rfl).2
  rw [← hPQ] at hminQ
  refine ((hcons _ hM (T P)).mp ⟨hTA, isMinOn_iff.mpr fun s hs ↦ ?_⟩).symm
  rw [expectedScore_mixture ha ENNReal.ofReal_ne_top hb ENNReal.ofReal_ne_top
      (hS (T P) hTA _ hM),
    expectedScore_mixture ha ENNReal.ofReal_ne_top hb ENNReal.ofReal_ne_top (hS s hs _ hM)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (isMinOn_iff.mp hminP s hs) (EReal.coe_ennreal_nonneg _))
    (mul_le_mul_of_nonneg_left (isMinOn_iff.mp hminQ s hs) (EReal.coe_ennreal_nonneg _))

end ProbabilityTheory.Elicitation

@[expose] public section

namespace ProbabilityTheory.Elicitation

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u

-- The facts the page states besides its definitions, which `elicitableFunctionals` bundles.
variable {Y : Type u} [MeasurableSpace Y] in
theorem elicitableFunctionals_spec :
    (∀ (C : Set (Measure Y)) (A : Set ℝ) (T : Measure Y → ℝ) (S : ℝ → Y → ℝ),
        T '' C ⊆ A → IsOrderSensitive C A T S → IsStrictlyConsistent C A T S) ∧
      (IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P} univ
          (fun t y ↦ (y - t) ^ 2) ∧
        IsStrictlyConsistent {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P}
          univ (fun P ↦ ∫ y, y ∂P) (fun t y ↦ (y - t) ^ 2)) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1,
        IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P}
            univ (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) ∧
          ∀ P ∈ {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P},
            (∀ t, IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ t ↔
              P.real (Iio t) ≤ τ ∧ τ ≤ P.real (Iic t)) ∧
            IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ
              (cdfQuantile P τ) :=
  ⟨fun _ _ _ _ ↦ isStrictlyConsistent_of_isOrderSensitive, mean_spec, fun _ hτ ↦ quantile_spec hτ⟩

/-- **Elicitable functionals.** Let $(\mathcal{Y}, \mathcal{A})$ be a measurable space of possible
observations, let $\mathcal{P}$ be a set of measures on it (in the source, a set of probability
measures; the definitions here do not need this), and let $T : \mathcal{P} \to \mathbb{R}$ be a
functional, also called a *property*, with image $\operatorname{im} T = T(\mathcal{P})$. Let
$A \subseteq \mathbb{R}$ be a set of allowed predictions (in the source, an interval with
$\operatorname{im} T \subseteq A$), and let $S$ and $V$ be maps from $\mathbb{R} \times \mathcal{Y}$
to $\mathbb{R}$, of which only the values at predictions $t \in A$ count.

For a measure $P$ on $\mathcal{Y}$ and $t \in \mathbb{R}$, the expected score
$E_{Y \sim P} S(t, Y)$ is the extended real
$\int S(t, y)^+ \, dP(y) - \int S(t, y)^- \, dP(y)$; it exists when $y \mapsto S(t, y)$ is
measurable and at least one of the two integrals is finite, and it is then the integral of
$S(t, \cdot)$, possibly infinite. (When both integrals are infinite, the difference is taken to be
$-\infty$; a scoring function, below, excludes this case.)

- A *$\mathcal{P}$-scoring function* is a map $S$ such that $E_{Y \sim P} S(t, Y)$ exists for
  every $t \in A$ and $P \in \mathcal{P}$; $S(t, y)$ is the penalty for predicting $t$ when $y$
  is observed.
- $S$ is *strictly $\mathcal{P}$-consistent* for $T$ if, for every $P \in \mathcal{P}$, $T(P)$ is
  the unique minimizer over $A$ of $t \mapsto E_{Y \sim P} S(t, Y)$; in particular $T(P) \in A$.
- $S$ is *$\mathcal{P}$-order sensitive* for $T$ if, for every $P \in \mathcal{P}$ and all
  $t_1, t_2 \in A$ with $t_2 < t_1 \le T(P)$ or $T(P) \le t_1 < t_2$, one has
  $E_{Y \sim P} S(t_1, Y) < E_{Y \sim P} S(t_2, Y)$. If $\operatorname{im} T \subseteq A$, an
  order-sensitive map is strictly consistent.
- $T$ is *elicitable* if it has a strictly $\mathcal{P}$-consistent $\mathcal{P}$-scoring
  function.
- $V$ is a *$\mathcal{P}$-identification function* for $T$ if there is a Lebesgue-null set
  $N \subseteq \mathbb{R}$ such that, for every $P \in \mathcal{P}$ and every $t$ in the interior
  of $\operatorname{im} T$ outside $N$, $V(t, \cdot)$ is $P$-integrable and
  $E_{Y \sim P} V(t, Y) = 0 \iff t = T(P)$; it is *oriented* if moreover
  $E_{Y \sim P} V(t, Y) > 0 \iff t > T(P)$ for those $t$ and $P$. $T$ is *identifiable* if it has
  a $\mathcal{P}$-identification function.

For example, let $\mathcal{Y} = \mathbb{R}$ and $A = \mathbb{R}$. On the probability measures with
finite second moment, $S(t, y) = (y - t)^2$ is a scoring function that is strictly consistent for
the mean $T(P) = \int y \, dP(y)$. For $\tau \in (0, 1)$, on the probability measures with finite
first moment, the pinball loss $S_\tau(t, y) = \tau (y - t)^+ + (1 - \tau)(y - t)^-$ is a scoring
function, and for each such $P$ the minimizers of $t \mapsto E_{Y \sim P} S_\tau(t, Y)$ are exactly
the $\tau$-quantiles of $P$, the $t$ with $P((-\infty, t)) \le \tau \le P((-\infty, t])$; among them
is $Q_P(\tau)$, where $Q_P$ is the quantile function of $P$. In this sense the pinball loss elicits
the $\tau$-quantile, viewed as a set-valued functional.

Source: the definitions are those of I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang,
*Elicitation and identification of properties*, Proceedings of the 27th Conference on Learning
Theory, PMLR 35 (2014), 482–526 (the PMLR version read), Section 2 (the strict consistency (1),
the order sensitivity (2), Definition 1, the identification functions (3) and (4), and Definition 3,
p. 3, where "consistent" in Definition 1 means (1)) and Section 3 (the formal definitions of scoring
and identification functions, p. 6), which are stated there for a set of probability measures and
an interval $A$ containing $\operatorname{im} T$. There an identification function is also asked to
be $P$-integrable at every $t \in A$ outside $N$. The source remarks after (2) that order-sensitive
scoring functions are consistent. The two examples are derived here: the source recalls that the
mean minimizes $E (Y - t)^2$ and the $\tau$-quantile the expected $\tau$-pinball loss (p. 1), with
no moment condition, and obtains the pinball loss in Section 5 ((21) with $g(r) = r$ and
$\kappa = 0$, pp. 9–10) for distributions on an interval with densities bounded away from zero,
whose $\tau$-quantile is unique. -/
noncomputable def elicitableFunctionals (Y : Type u) [MeasurableSpace Y] :
    {d : ElicitationNotions Y //
      d.expectedScore = expectedScore ∧ d.isScoringFunction = IsScoringFunction ∧
      d.isStrictlyConsistent = IsStrictlyConsistent ∧ d.isOrderSensitive = IsOrderSensitive ∧
      d.isElicitable = IsElicitable ∧ d.isIdentificationFunction = IsIdentificationFunction ∧
      d.isOrientedIdentificationFunction = IsOrientedIdentificationFunction ∧
      d.isIdentifiable = IsIdentifiable ∧
      (∀ (C : Set (Measure Y)) (A : Set ℝ) (T : Measure Y → ℝ) (S : ℝ → Y → ℝ),
        T '' C ⊆ A → d.isOrderSensitive C A T S → d.isStrictlyConsistent C A T S) ∧
      (IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P} univ
          (fun t y ↦ (y - t) ^ 2) ∧
        IsStrictlyConsistent {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp (fun y ↦ y) 2 P}
          univ (fun P ↦ ∫ y, y ∂P) (fun t y ↦ (y - t) ^ 2)) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1,
        IsScoringFunction {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P}
            univ (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻) ∧
          ∀ P ∈ {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y) P},
            (∀ t, IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ t ↔
              P.real (Iio t) ≤ τ ∧ τ ≤ P.real (Iic t)) ∧
            IsMinOn (expectedScore P (fun t y ↦ τ * (y - t)⁺ + (1 - τ) * (y - t)⁻)) univ
              (cdfQuantile P τ)} :=
  ⟨⟨expectedScore, IsScoringFunction, IsStrictlyConsistent, IsOrderSensitive, IsElicitable,
      IsIdentificationFunction, IsOrientedIdentificationFunction, IsIdentifiable⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, elicitableFunctionals_spec⟩

/-- **Elicitable functionals have convex level sets.** Let $(\mathcal{Y}, \mathcal{A})$ be a
measurable space, let $\mathcal{P}$ be a set of measures on it closed under mixtures, that is,
$\alpha P + (1 - \alpha) Q \in \mathcal{P}$ for all $P, Q \in \mathcal{P}$ and $\alpha \in [0, 1]$
(for instance a convex set of probability measures), let $A \subseteq \mathbb{R}$, and let
$T : \mathcal{P} \to \mathbb{R}$ be elicitable with predictions in $A$, in the sense of the
elicitable functionals' definitions. Then for every real $t$ the level set
$\{ P \in \mathcal{P} : T(P) = t \}$ is convex: $T(P) = T(Q)$ implies
$T(\alpha P + (1 - \alpha) Q) = T(P)$ for all $P, Q \in \mathcal{P}$ and $\alpha \in [0, 1]$.

Indeed, if $S$ is a strictly consistent scoring function and $t^* = T(P) = T(Q)$, then $t^*$
minimizes the expected score under $P$ and under $Q$, hence under the mixture, whose expected score
is the corresponding convex combination; strict consistency makes $t^*$ the mixture's value.

Source: I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, *Elicitation and identification of
properties*, Proceedings of the 27th Conference on Learning Theory, PMLR 35 (2014), 482–526 (the
PMLR version read), Theorem 2 (p. 3), with its proof in Appendix B (Theorem 13, p. 16, after
Osband), stated there for a convex set of probability measures. The source's proof takes the
mixture's expected score to be the convex combination; that this holds for extended-real expected
scores, whenever the expected scores under the mixture exist, is proved here. -/
theorem convex_levelSets_of_elicitable {Y : Type u} [MeasurableSpace Y] {C : Set (Measure Y)}
    {A : Set ℝ} {T : Measure Y → ℝ}
    (hC : ∀ P ∈ C, ∀ Q ∈ C, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q ∈ C)
    (hT : (elicitableFunctionals Y).1.isElicitable C A T) :
    (∀ t : ℝ, ∀ P ∈ {P ∈ C | T P = t}, ∀ Q ∈ {P ∈ C | T P = t}, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q ∈ {P ∈ C | T P = t}) ∧
      ∀ P ∈ C, ∀ Q ∈ C, T P = T Q → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        T (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) = T P := by
  have key := mixture_eq_of_isElicitable hC hT
  exact ⟨fun t P hP Q hQ α h0 h1 ↦ ⟨hC P hP.1 Q hQ.1 α h0 h1,
    (key P hP.1 Q hQ.1 (hP.2.trans hQ.2.symm) α h0 h1).trans hP.2⟩, key⟩

end ProbabilityTheory.Elicitation
