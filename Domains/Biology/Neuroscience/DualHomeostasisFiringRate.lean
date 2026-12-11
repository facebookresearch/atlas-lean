/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic firing-rate moments under dual homeostasis

At a given state of the slow controls, let `R` have the stationary firing-rate law. The two
components of the averaged vector field are proportional to `f(t) - E[f(R)]`, one for each
feedback function and its target `t`. Their positive time scales do not affect their zeros.
The proof first integrates the exact Taylor expansion of each feedback, then eliminates the
variance between the two nullcline equations. This identifies a pair of moments, not a unique
control state realizing them, nor its stability.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Neuroscience.DualHomeostasis

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- For a real feedback function `f` and target `t`, the relative curvature is `f''(t)/f'(t)`.
The fixed-point theorem uses this ratio only at targets with nonzero slope.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Theorem 1, https://doi.org/10.1186/s13408-017-0043-7. -/
def relativeCurvature (f : ℝ → ℝ) (t : ℝ) : ℝ := iteratedDeriv 2 f t / deriv f t

/-- For target difference `d = b - a` and relative curvatures `A, B`, the coefficient `k` is
`(A + B) / (A - B - A * B * d)`. Its use in the moment formulas requires a nonzero denominator.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Theorem 1, https://doi.org/10.1186/s13408-017-0043-7. -/
def couplingRatio (d A B : ℝ) : ℝ := (A + B) / (A - B - A * B * d)

/-- For targets `a, b` and relative curvatures `A, B`, the characteristic mean is
`(a + b)/2 + (b - a)*k/2`, with `k = couplingRatio (b - a) A B`.
The fixed-point interpretation requires `A ≠ B` and `A - B - A*B*(b-a) ≠ 0`.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Theorem 1, https://doi.org/10.1186/s13408-017-0043-7. -/
def characteristicMean (a b A B : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * couplingRatio (b - a) A B

/-- For target difference `d` and relative curvatures `A, B`, the characteristic variance is
`d/(B-A) * (2 - d/4 * ((B-A)*(1+k²) - 2*(A+B)*k))`, with `k = couplingRatio d A B`.
The fixed-point interpretation requires `A ≠ B` and `A - B - A*B*d ≠ 0`; a negative value
cannot be realized by a firing-rate distribution.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Theorem 1, https://doi.org/10.1186/s13408-017-0043-7. -/
def characteristicVariance (d A B : ℝ) : ℝ :=
  let k := couplingRatio d A B
  d / (B - A) * (2 - d / 4 * ((B - A) * (1 + k ^ 2) - 2 * (A + B) * k))

private def nullcline (t K m v : ℝ) : ℝ := K * (v + (m - t) ^ 2) + 2 * (m - t)

private theorem nullclines_iff (a b A B m v : ℝ) (hAB : A ≠ B)
    (hD : A - B - A * B * (b - a) ≠ 0) :
    nullcline a A m v = 0 ∧ nullcline b B m v = 0 ↔
      m = characteristicMean a b A B ∧ v = characteristicVariance (b - a) A B := by
  let k := couplingRatio (b - a) A B
  have hk : k * (A - B - A * B * (b - a)) = A + B := div_mul_cancel₀ _ hD
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hmean : B * nullcline a A m v - A * nullcline b B m v = 0 ↔
      m = characteristicMean a b A B := by
    have h : B * nullcline a A m v - A * nullcline b B m v =
        (-2 * (A - B - A * B * (b - a))) * (m - characteristicMean a b A B) := by
      unfold nullcline characteristicMean
      dsimp only [k] at hk
      linear_combination -(b - a) * hk
    rw [h, mul_eq_zero, sub_eq_zero]
    simp [hD]
  have hvar (hm : m = characteristicMean a b A B) :
      nullcline b B m v - nullcline a A m v = 0 ↔
        v = characteristicVariance (b - a) A B := by
    have h : nullcline b B m v - nullcline a A m v =
        (B - A) * (v - characteristicVariance (b - a) A B) := by
      rw [hm]
      unfold nullcline characteristicMean characteristicVariance
      field_simp [hBA] <;> ring
    simp only [h, mul_eq_zero, hBA, false_or, sub_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    have hm := hmean.mp (by simp [ha, hb])
    exact ⟨hm, (hvar hm).mp (by simp [ha, hb])⟩
  · rintro ⟨hm, hv⟩
    have h₁ := hmean.mpr hm
    have h₂ := (hvar hm).mpr hv
    have h : (B - A) * nullcline a A m v = 0 := by linear_combination h₁ + A * h₂
    have ha := (mul_eq_zero.mp h).resolve_left hBA
    exact ⟨ha, (sub_eq_zero.mp h₂).trans ha⟩

private theorem feedback_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t x : ℝ)
    (hc : ∀ y ∈ uIoo t x, iteratedDeriv 2 f y = iteratedDeriv 2 f t) :
    f x = f t + deriv f t * (x - t) + (iteratedDeriv 2 f t / 2) * (x - t) ^ 2 := by
  by_cases h : t = x
  · simp [h]
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hf.contDiffOn
  have hd := (hf.differentiable (by decide) t).derivWithin
    (uniqueDiffOn_uIcc h t left_mem_uIcc)
  rw [hc y hy] at he
  norm_num [taylorWithinEval_succ, iteratedDerivWithin_one, hd, Nat.factorial, smul_eq_mul] at he
  linarith

private theorem averaged_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ℝ) (hs : deriv f t ≠ 0)
    (hc : ∀ᵐ ω ∂P, ∀ y ∈ uIoo t (R ω), iteratedDeriv 2 f y = iteratedDeriv 2 f t) :
    f t - (∫ ω, f (R ω) ∂P) = 0 ↔
      nullcline t (relativeCurvature f t) (∫ ω, R ω ∂P) (variance R P) = 0 := by
  have hL : MemLp (fun ω => R ω - t) 2 P := hR.sub (memLp_const t)
  have h₁ : Integrable (fun ω => R ω - t) P := hL.integrable one_le_two
  have hE : (∫ ω, R ω - t ∂P) = (∫ ω, R ω ∂P) - t := by
    rw [integral_sub (hR.integrable one_le_two) (integrable_const t)]; simp
  have hV := variance_eq_sub hL
  change variance (fun ω => R ω - t) P = (∫ ω, (R ω - t) ^ 2 ∂P) - (∫ ω, R ω - t ∂P) ^ 2 at hV
  rw [variance_sub_const hR.aestronglyMeasurable, hE] at hV
  have hTaylor := integral_congr_ae (hc.mono fun ω h => feedback_taylor hf t (R ω) h)
  calc
    f t - (∫ ω, f (R ω) ∂P) = 0 ↔
        deriv f t * ((∫ ω, R ω ∂P) - t) + iteratedDeriv 2 f t / 2 *
          (variance R P + ((∫ ω, R ω ∂P) - t) ^ 2) = 0 := by
      have hlin : Integrable (fun ω => f t + deriv f t * (R ω - t)) P :=
        (integrable_const (f t)).add (h₁.const_mul (deriv f t))
      have hconst : (∫ _ : Ω, f t ∂P) = f t := by simp
      rw [hTaylor, integral_add hlin (hL.integrable_sq.const_mul (iteratedDeriv 2 f t / 2)),
        integral_add (integrable_const (f t)) (h₁.const_mul (deriv f t)), hconst,
        integral_const_mul, integral_const_mul, hE, eq_add_of_sub_eq hV.symm]
      constructor <;> intro h <;> linarith
    _ ↔ _ := by
      unfold relativeCurvature nullcline
      constructor <;> intro h
      · field_simp [hs] <;> linear_combination 2 * h
      · field_simp [hs] at h
        linear_combination h / 2

/-- At one state, the averaged dual homeostatic feedbacks both vanish if and only if the mean
and variance of the stationary firing rate equal the characteristic values of Theorem 1.
`P` is a probability measure and the real firing rate `R` has finite second moment under `P`.
Each feedback is twice continuously differentiable and has nonzero slope at its own target.
Almost surely, each second derivative equals its target value throughout the open interval
between its target and `R`. This is the interval condition used by the Taylor expansion:
constancy just on a disconnected support need not control the intervening values.
The two target relative curvatures differ and the denominator of `couplingRatio` is nonzero.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Theorem 1, averaged system (7) and equations (8)–(9),
https://doi.org/10.1186/s13408-017-0043-7. -/
theorem averaged_fixedPoint_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a b : ℝ)
    (hsf : deriv f a ≠ 0) (hsg : deriv g b ≠ 0)
    (hfc : ∀ᵐ ω ∂P, ∀ y ∈ uIoo a (R ω), iteratedDeriv 2 f y = iteratedDeriv 2 f a)
    (hgc : ∀ᵐ ω ∂P, ∀ y ∈ uIoo b (R ω), iteratedDeriv 2 g y = iteratedDeriv 2 g b)
    (hdiff : relativeCurvature f a ≠ relativeCurvature g b)
    (hden : relativeCurvature f a - relativeCurvature g b -
      relativeCurvature f a * relativeCurvature g b * (b - a) ≠ 0) :
    f a - (∫ ω, f (R ω) ∂P) = 0 ∧ g b - (∫ ω, g (R ω) ∂P) = 0 ↔
      (∫ ω, R ω ∂P) = characteristicMean a b (relativeCurvature f a) (relativeCurvature g b) ∧
      variance R P = characteristicVariance (b - a) (relativeCurvature f a)
        (relativeCurvature g b) := by
  rw [averaged_zero_iff hR hf a hsf hfc, averaged_zero_iff hR hg b hsg hgc]
  exact nullclines_iff _ _ _ _ _ _ hdiff hden

/-- Fix a first target `a` and two distinct relative curvatures `A, B`. As the nonzero target
separation `d` tends to zero, the displacement of the characteristic mean from the target
midpoint, divided by `d`, tends to `(A+B)/(A-B)/2`. The characteristic variance divided by `d`
tends to `2/(B-A)`. For fixed distinct curvatures this is the small-separation regime.
Sources: Cannon and Miller, *Stable Control of Firing Rate Mean and Variance by Dual Homeostatic
Mechanisms*, Corollary 1, https://doi.org/10.1186/s13408-017-0043-7. -/
theorem characteristicMoments_firstOrder (a A B : ℝ) (hAB : A ≠ B) :
    Tendsto (fun d => (characteristicMean a (a + d) A B - (a + (a + d)) / 2) / d)
      (𝓝[≠] 0) (𝓝 ((A + B) / (A - B) / 2)) ∧
    Tendsto (fun d => characteristicVariance d A B / d) (𝓝[≠] 0) (𝓝 (2 / (B - A))) := by
  have hk : ContinuousAt (fun d => couplingRatio d A B) 0 := by
    unfold couplingRatio
    fun_prop (disch := simp [sub_ne_zero.mpr hAB])
  have hd : ∀ᶠ d : ℝ in 𝓝[≠] 0, d ≠ 0 := self_mem_nhdsWithin
  have h₁ : Tendsto (fun d => couplingRatio d A B / 2) (𝓝[≠] 0)
      (𝓝 (couplingRatio 0 A B / 2)) := (hk.div_const 2).tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : ContinuousAt (fun d : ℝ => (2 - d / 4 * ((B - A) *
      (1 + couplingRatio d A B ^ 2) - 2 * (A + B) * couplingRatio d A B)) / (B - A)) 0 := by
    fun_prop
  constructor
  · have hk₀ : couplingRatio 0 A B = (A + B) / (A - B) := by simp [couplingRatio]
    rw [hk₀] at h₁
    apply h₁.congr'
    filter_upwards [hd] with d hd
    simp only [characteristicMean, add_sub_cancel_left]
    field_simp [hd] <;> ring
  · apply Tendsto.congr' ?_ (by simpa using h₂.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hd] with d hd
    unfold characteristicVariance
    field_simp [hd, sub_ne_zero.mpr hAB.symm] <;> ring

end Domains.Biology.Neuroscience.DualHomeostasis
