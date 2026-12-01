/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Variance and skewness of `log (1 + X)`

For a nonnegative random variable `X`, the transform `log (1 + X)` used on count data damps the
variance and does not increase the skewness:

* `variance_log_one_add_le`, `variance_log_one_add_lt`: `Var (log (1 + X)) ≤ Var X`, strictly
  when `Var X > 0`, since `x ↦ log (1 + x)` is a contraction of `[0, ∞)`;
* `variance_log_one_add_le_mul`: `Var (log (1 + X)) ≤ 4 (1 + log (1 + m)²) Var X / (1 + m)²`
  with `m = E X`;
* `variance_log_one_add_poissonMeasure_pos`, `tendsto_variance_log_one_add_poissonMeasure`,
  `not_exists_variance_log_one_add_poissonMeasure_eq_const`: for a Poisson count `N` of mean
  `r`, whose variance is `r`, the variance of `log (1 + N)` is positive for `r > 0` and tends to
  `0` as `r → ∞`, so it is not constant in the mean;
* `skewness_log_one_add_le`: the skewness of `log (1 + X)` is at most that of `X`. In the convex
  transformation order of van Zwet (1964), `log (1 + X)`, a concave increasing function of `X`,
  is less skewed to the right than `X`; this compares their moment skewnesses. The inequality can
  be an equality, as for every two-point distribution.

The core of the last result is `integral_pow_three_le_integral_comp_pow_three`: if `V = h U`
with `h` strictly increasing, `h x - x` changing sign as a quadratic `(x - x₁) (x - x₂)` does,
and `U`, `V` have the same first two moments, then `E U³ ≤ E V³`, since the cubic
`Q x = ∫ (x - x₁) (x - x₂)` satisfies `Q u ≤ Q (h u)` for every `u`.

## References

* W. R. van Zwet, *Convex Transformations of Random Variables*, Mathematical Centre Tracts 7,
  Mathematisch Centrum, Amsterdam, 1964.
* M. D. Luecken and F. J. Theis, *Current best practices in single-cell RNA-seq analysis: a
  tutorial*, Mol. Syst. Biol. 15 (2019), e8746, "Normalization".
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Elementary bounds -/

lemma abs_log_one_add_sub_log_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have h1 : 0 < 1 + y := by linarith
  have hle : Real.log (1 + y) ≤ Real.log (1 + x) := Real.log_le_log h1 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / (1 + y) by positivity)
  rw [Real.log_div (by linarith) h1.ne'] at hlog
  have h2 : (1 + x) / (1 + y) - 1 ≤ x - y := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith
  linarith

lemma abs_log_one_add_sub_log_one_add_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    |Real.log (1 + x) - Real.log (1 + y)| < |x - y| := by
  wlog hlt : y < x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy)
  have h1 : 0 < 1 + y := by linarith
  have hle : Real.log (1 + y) ≤ Real.log (1 + x) := Real.log_le_log h1 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (sub_pos.mpr hlt)]
  have hne : (1 + x) / (1 + y) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h1.ne']
    intro h
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (show 0 < (1 + x) / (1 + y) by positivity) hne
  rw [Real.log_div (by linarith) h1.ne'] at hlog
  have h2 : (1 + x) / (1 + y) - 1 ≤ x - y := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith
  linarith

-- The square of `log (1 + x) - log (1 + m)` is at most `(1 + log (1 + m)²)` times the square of
-- `2 (x - m) / (1 + m)`, for `x, m ≥ 0`.
lemma sq_log_one_add_sub_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (Real.log (1 + x) - Real.log (1 + m)) ^ 2 ≤
      (1 + Real.log (1 + m) ^ 2) * (2 * (x - m) / (1 + m)) ^ 2 := by
  have ha : 0 < 1 + x := by linarith
  have hb : 0 < 1 + m := by linarith
  have hla : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hq : 0 ≤ (2 * (x - m) / (1 + m)) ^ 2 := sq_nonneg _
  by_cases hcase : 1 + m ≤ 2 * (1 + x)
  · -- `|log (1 + x) - log (1 + m)| ≤ 2 |x - m| / (1 + m)`
    have hbound : |Real.log (1 + x) - Real.log (1 + m)| ≤ |2 * (x - m) / (1 + m)| := by
      rcases le_total m x with hmx | hxm
      · have hle : Real.log (1 + m) ≤ Real.log (1 + x) := Real.log_le_log hb (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by positivity)]
        have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / (1 + m) by positivity)
        rw [Real.log_div ha.ne' hb.ne', div_sub_one hb.ne'] at hlog
        have : (1 + x - (1 + m)) / (1 + m) ≤ 2 * (x - m) / (1 + m) := by
          apply div_le_div_of_nonneg_right _ hb.le
          linarith
        linarith
      · have hle : Real.log (1 + x) ≤ Real.log (1 + m) := Real.log_le_log ha (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith) hb.le)]
        have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + m) / (1 + x) by positivity)
        rw [Real.log_div hb.ne' ha.ne', div_sub_one ha.ne'] at hlog
        have : (1 + m - (1 + x)) / (1 + x) ≤ -(2 * (x - m) / (1 + m)) := by
          rw [← neg_div, div_le_div_iff₀ ha hb]
          nlinarith
        linarith
    have hsq : (Real.log (1 + x) - Real.log (1 + m)) ^ 2 ≤ (2 * (x - m) / (1 + m)) ^ 2 :=
      sq_le_sq.mpr hbound
    nlinarith [sq_nonneg (Real.log (1 + m))]
  · push Not at hcase
    -- here `x < m`, `0 ≤ log (1 + m) - log (1 + x) ≤ log (1 + m)` and `2 (m - x) > 1 + m`
    have hle : Real.log (1 + x) ≤ Real.log (1 + m) := Real.log_le_log ha (by linarith)
    have hone : 1 ≤ (2 * (x - m) / (1 + m)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity), one_mul]
      nlinarith
    have hsq : (Real.log (1 + x) - Real.log (1 + m)) ^ 2 ≤ Real.log (1 + m) ^ 2 := by
      have h0 : 0 ≤ Real.log (1 + m) - Real.log (1 + x) := sub_nonneg.mpr hle
      nlinarith
    nlinarith [sq_nonneg (Real.log (1 + m))]

/-! ### Variance of `log (1 + X)` -/

lemma aestronglyMeasurable_log_one_add {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    AEStronglyMeasurable (fun ω => Real.log (1 + X ω)) P :=
  (Real.measurable_log.comp_aemeasurable (aemeasurable_const.add hX.aemeasurable))
    |>.aestronglyMeasurable

/-- **`log (1 + X)` damps the variance.** For a square-integrable random variable `X ≥ 0` on a
probability space, `Var (log (1 + X)) ≤ Var X`. -/
theorem variance_log_one_add_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Var[fun ω => Real.log (1 + X ω); P] ≤ Var[X; P] := by
  have hm : 0 ≤ P[X] := integral_nonneg_of_ae h0
  have hY := aestronglyMeasurable_log_one_add (P := P) hX.aestronglyMeasurable
  calc Var[fun ω => Real.log (1 + X ω); P]
      = Var[fun ω => Real.log (1 + X ω) - Real.log (1 + P[X]); P] :=
        (variance_sub_const hY _).symm
    _ ≤ P[fun ω => (Real.log (1 + X ω) - Real.log (1 + P[X])) ^ 2] :=
        variance_le_expectation_sq (hY.sub aestronglyMeasurable_const)
    _ ≤ P[fun ω => (X ω - P[X]) ^ 2] := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((hX.sub (memLp_const _)).integrable_sq) ?_
        filter_upwards [h0] with ω hω
        exact sq_le_sq.mpr (abs_log_one_add_sub_log_one_add_le hω hm)
    _ = Var[X; P] := (variance_eq_integral hX.aestronglyMeasurable.aemeasurable).symm

/-- **`log (1 + X)` strictly damps a positive variance.** For a square-integrable random
variable `X ≥ 0` on a probability space with `Var X > 0`, `Var (log (1 + X)) < Var X`. -/
theorem variance_log_one_add_lt [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hvar : 0 < Var[X; P]) :
    Var[fun ω => Real.log (1 + X ω); P] < Var[X; P] := by
  have hm : 0 ≤ P[X] := integral_nonneg_of_ae h0
  have hY := aestronglyMeasurable_log_one_add (P := P) hX.aestronglyMeasurable
  set f : Ω → ℝ := fun ω => (Real.log (1 + X ω) - Real.log (1 + P[X])) ^ 2 with hf
  set g : Ω → ℝ := fun ω => (X ω - P[X]) ^ 2 with hg
  have hgi : Integrable g P := (hX.sub (memLp_const _)).integrable_sq
  have hfg : f ≤ᵐ[P] g := by
    filter_upwards [h0] with ω hω
    exact sq_le_sq.mpr (abs_log_one_add_sub_log_one_add_le hω hm)
  have hfm : AEStronglyMeasurable f P := (hY.sub aestronglyMeasurable_const).pow 2
  have hfi : Integrable f P := hgi.mono' hfm (by
    filter_upwards [hfg] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω)
  -- `X` is not almost surely equal to its mean, where `f < g`
  have hpos : 0 < P[g - f] := by
    have hnn : 0 ≤ᵐ[P] g - f := by
      filter_upwards [hfg] with ω hω
      exact sub_nonneg.mpr hω
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hgi.sub hfi)]
    by_contra hcon
    rw [not_lt, nonpos_iff_eq_zero] at hcon
    have hae : ∀ᵐ ω ∂P, X ω = P[X] := by
      have h1 : ∀ᵐ ω ∂P, (g - f) ω = 0 := by
        rw [ae_iff]
        simpa [Function.support] using hcon
      filter_upwards [h1, h0] with ω hω hω0
      by_contra hne
      have := abs_log_one_add_sub_log_one_add_lt hω0 hm hne
      have hlt : f ω < g ω := sq_lt_sq.mpr this
      simp only [Pi.sub_apply] at hω
      linarith
    have : Var[X; P] = 0 := by
      rw [variance_congr hae, variance_eq_integral aemeasurable_const]
      simp
    linarith
  calc Var[fun ω => Real.log (1 + X ω); P]
      = Var[fun ω => Real.log (1 + X ω) - Real.log (1 + P[X]); P] :=
        (variance_sub_const hY _).symm
    _ ≤ P[f] := variance_le_expectation_sq (hY.sub aestronglyMeasurable_const)
    _ < P[g] := by
        simp only [Pi.sub_apply] at hpos
        rw [integral_sub hgi hfi] at hpos
        linarith
    _ = Var[X; P] := (variance_eq_integral hX.aestronglyMeasurable.aemeasurable).symm

/-- **A bound on the variance of `log (1 + X)` by the variance of `X`.** For a square-integrable
random variable `X ≥ 0` on a probability space with mean `m = E X`,
`Var (log (1 + X)) ≤ 4 (1 + log (1 + m)²) Var X / (1 + m)²`. -/
theorem variance_log_one_add_le_mul [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Var[fun ω => Real.log (1 + X ω); P] ≤
      4 * (1 + Real.log (1 + P[X]) ^ 2) * Var[X; P] / (1 + P[X]) ^ 2 := by
  have hm : 0 ≤ P[X] := integral_nonneg_of_ae h0
  have hY := aestronglyMeasurable_log_one_add (P := P) hX.aestronglyMeasurable
  have hb : 0 < 1 + P[X] := by linarith
  calc Var[fun ω => Real.log (1 + X ω); P]
      = Var[fun ω => Real.log (1 + X ω) - Real.log (1 + P[X]); P] :=
        (variance_sub_const hY _).symm
    _ ≤ P[fun ω => (Real.log (1 + X ω) - Real.log (1 + P[X])) ^ 2] :=
        variance_le_expectation_sq (hY.sub aestronglyMeasurable_const)
    _ ≤ P[fun ω => 4 * (1 + Real.log (1 + P[X]) ^ 2) / (1 + P[X]) ^ 2 * (X ω - P[X]) ^ 2] := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (((hX.sub (memLp_const _)).integrable_sq).const_mul _) ?_
        filter_upwards [h0] with ω hω
        have := sq_log_one_add_sub_le hω hm
        calc (Real.log (1 + X ω) - Real.log (1 + P[X])) ^ 2
            ≤ (1 + Real.log (1 + P[X]) ^ 2) * (2 * (X ω - P[X]) / (1 + P[X])) ^ 2 := this
          _ = 4 * (1 + Real.log (1 + P[X]) ^ 2) / (1 + P[X]) ^ 2 * (X ω - P[X]) ^ 2 := by
            field_simp
            ring
    _ = 4 * (1 + Real.log (1 + P[X]) ^ 2) * Var[X; P] / (1 + P[X]) ^ 2 := by
        rw [integral_const_mul, ← variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
        ring

/-! ### Poisson counts -/

/-- **The variance of `log (1 + N)` for a Poisson count is positive.** For a Poisson count `N`
of mean `r > 0`, the variance of `log (1 + N)` is positive. -/
theorem variance_log_one_add_poissonMeasure_pos {r : ℝ≥0} (hr : 0 < r) :
    0 < Var[fun n : ℕ => Real.log (1 + n); poissonMeasure r] := by
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure r)
  have hY : MemLp (fun n : ℕ => Real.log (1 + n)) 2 (poissonMeasure r) :=
    hmem.of_le (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by simp)),
        abs_of_nonneg (Nat.cast_nonneg n)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + n by positivity)
      linarith)
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
  have hae : ∀ᵐ n : ℕ ∂(poissonMeasure r), Real.log (1 + (n : ℝ)) =
      ∫ k, Real.log (1 + (k : ℝ)) ∂(poissonMeasure r) :=
    ae_eq_integral_of_variance_eq_zero hY h.symm
  rw [ae_iff_of_countable] at hae
  have hpos (n : ℕ) : poissonMeasure r ({n} : Set ℕ) ≠ 0 := by
    have hr' : (0 : ℝ) < r := hr
    rw [poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h0 := hae 0 (hpos 0)
  have h1 := hae 1 (hpos 1)
  simp only [Nat.cast_zero, add_zero, Real.log_one, Nat.cast_one] at h0 h1
  rw [← h0] at h1
  have : (0 : ℝ) < Real.log (1 + 1) := Real.log_pos (by norm_num)
  linarith

/-- **A bound on the variance of `log (1 + N)` for a Poisson count.** For a Poisson count `N` of
mean `r`, `Var (log (1 + N)) ≤ 4 r (1 + log (1 + r)²) / (1 + r)²`. -/
theorem variance_log_one_add_poissonMeasure_le (r : ℝ≥0) :
    Var[fun n : ℕ => Real.log (1 + n); poissonMeasure r] ≤
      4 * (1 + Real.log (1 + r) ^ 2) * r / (1 + r) ^ 2 := by
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure r)
  have := variance_log_one_add_le_mul hmem (Eventually.of_forall fun n => Nat.cast_nonneg n)
  rwa [integral_natCast_poissonMeasure, variance_natCast_poissonMeasure] at this

/-- **The variance of `log (1 + N)` for a Poisson count tends to `0`.** For a Poisson count `N`
of mean `r`, whose variance is `r`, the variance of `log (1 + N)` tends to `0` as `r → ∞`. -/
theorem tendsto_variance_log_one_add_poissonMeasure :
    Tendsto (fun r : ℝ≥0 => Var[fun n : ℕ => Real.log (1 + n); poissonMeasure r]) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ≥0 => 4 * (1 + Real.log (1 + r) ^ 2) / (1 + r)) atTop (𝓝 0) := by
    have hcoe : Tendsto (fun r : ℝ≥0 => (r : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have h1 : Tendsto (fun r : ℝ≥0 => (1 + (r : ℝ))) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hcoe
    have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h3 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h4 := ((h3.add h2).comp h1).const_mul 4
    simp only [mul_zero, add_zero, one_mul, Function.comp_def] at h4
    refine h4.congr' (Eventually.of_forall fun r => ?_)
    have : (0 : ℝ) < 1 + r := by positivity
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun r => variance_nonneg _ _) fun r => ?_
  refine (variance_log_one_add_poissonMeasure_le r).trans ?_
  have hb : (0 : ℝ) < 1 + r := by positivity
  rw [div_le_div_iff₀ (by positivity) hb]
  have hL : 0 ≤ 4 * (1 + Real.log (1 + r) ^ 2) := by positivity
  have hr : (r : ℝ) ≤ 1 + r := by linarith
  calc 4 * (1 + Real.log (1 + ↑r) ^ 2) * ↑r * (1 + ↑r)
      ≤ 4 * (1 + Real.log (1 + ↑r) ^ 2) * (1 + r) * (1 + ↑r) := by gcongr
    _ = 4 * (1 + Real.log (1 + ↑r) ^ 2) * (1 + ↑r) ^ 2 := by ring

/-- **The variance of `log (1 + N)` for a Poisson count depends on the mean.** No constant `c`
is the variance of `log (1 + N)` for every Poisson count `N` of positive mean `r`. -/
theorem not_exists_variance_log_one_add_poissonMeasure_eq_const :
    ¬ ∃ c : ℝ, ∀ r : ℝ≥0, 0 < r → Var[fun n : ℕ => Real.log (1 + n); poissonMeasure r] = c := by
  rintro ⟨c, hc⟩
  have hlim : Tendsto (fun _ : ℝ≥0 => c) atTop (𝓝 0) :=
    tendsto_variance_log_one_add_poissonMeasure.congr' <|
      (eventually_gt_atTop 0).mono fun r hr => hc r hr
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have := variance_log_one_add_poissonMeasure_pos (r := 1) one_pos
  rw [hc 1 one_pos, hc0] at this
  exact lt_irrefl 0 this

/-! ### Skewness -/

/-- The skewness of a real random variable `X` under `μ`: its third central moment
`E (X - E X)³` divided by the cube `√(Var X)³` of its standard deviation, which makes it `0`
when the variance is `0`. -/
noncomputable def skewness (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  μ[fun ω => (X ω - μ[X]) ^ 3] / √(Var[X; μ]) ^ 3

lemma integrable_pow_three_of_memLp [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : MemLp U 3 P) :
    Integrable (fun ω => U ω ^ 3) P := by
  have hU' : MemLp U ((3 : ℕ) : ℝ≥0∞) P := by simpa using hU
  refine (hU'.integrable_norm_pow (by norm_num)).mono' (hU.aestronglyMeasurable.pow 3)
    (Eventually.of_forall fun ω => ?_)
  simp [norm_pow]

/-- **Third moments under an increasing transformation.** Let `h : ℝ → ℝ` be
strictly increasing, and let `x₁`, `x₂` be such that `0 ≤ (x - x₁) * (x - x₂)` wherever
`x < h x` and `(x - x₁) * (x - x₂) ≤ 0` wherever `h x < x`. If `U` and `h ∘ U` are in `L³` on a
probability space and have the same mean and the same second moment, then
`E U³ ≤ E (h U)³`. -/
theorem integral_pow_three_le_integral_comp_pow_three [IsProbabilityMeasure P] {U : Ω → ℝ}
    {h : ℝ → ℝ} (hh : StrictMono h) {x₁ x₂ : ℝ}
    (hpos : ∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂))
    (hneg : ∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0)
    (hU : MemLp U 3 P) (hV : MemLp (fun ω => h (U ω)) 3 P)
    (h1 : P[fun ω => h (U ω)] = P[U])
    (h2 : P[fun ω => h (U ω) ^ 2] = P[fun ω => U ω ^ 2]) :
    P[fun ω => U ω ^ 3] ≤ P[fun ω => h (U ω) ^ 3] := by
  set Q : ℝ → ℝ := fun x => x ^ 3 / 3 - (x₁ + x₂) / 2 * x ^ 2 + x₁ * x₂ * x with hQ
  have hQd (x : ℝ) : HasDerivAt Q ((x - x₁) * (x - x₂)) x := by
    have := (((hasDerivAt_pow 3 x).div_const 3).sub
      ((hasDerivAt_pow 2 x).const_mul ((x₁ + x₂) / 2))).add ((hasDerivAt_id x).const_mul (x₁ * x₂))
    convert this using 1
    · funext y
      simp only [hQ, Pi.add_apply, Pi.sub_apply, id_eq]
    · push_cast
      ring
  have hQcont : Continuous Q := by
    simp only [hQ]
    fun_prop
  have hQpt (u : ℝ) : Q u ≤ Q (h u) := by
    rcases le_or_gt u (h u) with hu | hu
    · have hmono : MonotoneOn Q (Icc u (h u)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hQcont.continuousOn
          (fun x _ => (hQd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(hQd x).deriv]
        exact hpos x (hx.2.trans (hh hx.1))
      exact hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    · have hanti : AntitoneOn Q (Icc (h u) u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hQcont.continuousOn
          (fun x _ => (hQd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(hQd x).deriv]
        exact hneg x ((hh hx.2).trans hx.1)
      exact hanti (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  have hexp (W : Ω → ℝ) (hW : MemLp W 3 P) :
      Integrable (fun ω => Q (W ω)) P ∧ P[fun ω => Q (W ω)] =
        P[fun ω => W ω ^ 3] / 3 - (x₁ + x₂) / 2 * P[fun ω => W ω ^ 2] + x₁ * x₂ * P[W] := by
    have i1 : Integrable W P := hW.integrable (by norm_num)
    have i2 : Integrable (fun ω => W ω ^ 2) P :=
      (hW.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
    have i3 : Integrable (fun ω => W ω ^ 3) P := integrable_pow_three_of_memLp hW
    have j1 : Integrable (fun ω => W ω ^ 3 / 3 - (x₁ + x₂) / 2 * W ω ^ 2) P :=
      (i3.div_const 3).sub (i2.const_mul _)
    have j2 : Integrable (fun ω => x₁ * x₂ * W ω) P := i1.const_mul _
    refine ⟨j1.add j2, ?_⟩
    simp only [hQ]
    rw [integral_add j1 j2, integral_sub (i3.div_const 3) (i2.const_mul _), integral_div,
      integral_const_mul, integral_const_mul]
  obtain ⟨iQU, eQU⟩ := hexp U hU
  obtain ⟨iQV, eQV⟩ := hexp (fun ω => h (U ω)) hV
  have hmono := integral_mono iQU iQV fun ω => hQpt (U ω)
  rw [eQU, eQV, h1, h2] at hmono
  linarith

lemma exists_sign_quadratic_of_convexOn {D : ℝ → ℝ} (hD : ConvexOn ℝ univ D)
    (hlo : BddBelow {x | D x < 0}) (hhi : BddAbove {x | D x < 0}) :
    ∃ x₁ x₂ : ℝ, (∀ x, 0 < D x → 0 ≤ (x - x₁) * (x - x₂)) ∧
      (∀ x, D x < 0 → (x - x₁) * (x - x₂) ≤ 0) := by
  by_cases hne : {x | D x < 0}.Nonempty
  · refine ⟨sInf {x | D x < 0}, sSup {x | D x < 0}, fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨x0, hx0⟩ := hne
      have hab : sInf {x | D x < 0} ≤ sSup {x | D x < 0} :=
        (csInf_le hlo hx0).trans (le_csSup hhi hx0)
      have hx₁ : sInf {x | D x < 0} < x := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      have hx₂ : x < sSup {x | D x < 0} := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨x0, hx0⟩ hx₁
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup ⟨x0, hx0⟩ hx₂
      have hseg : x ∈ segment ℝ y z := by
        rw [segment_eq_Icc (hyx.trans hxz).le]
        exact ⟨hyx.le, hxz.le⟩
      have := hD.le_on_segment (mem_univ y) (mem_univ z) hseg
      have hmax : max (D y) (D z) < 0 := max_lt hy hz
      linarith
    · have h1 : sInf {x | D x < 0} ≤ x := csInf_le hlo hx
      have h2 : x ≤ sSup {x | D x < 0} := le_csSup hhi hx
      nlinarith
  · exact ⟨0, 0, fun x _ => by nlinarith [sq_nonneg x], fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- **`log (1 + X)` does not increase the skewness.** For a random variable `X ≥ 0` in `L³` on a
probability space with `Var X > 0`, the skewness of `log (1 + X)` is at most that of `X`.
Equality can hold, as for a two-point distribution. In the convex transformation order of van
Zwet (1964), `log (1 + X)` is less skewed to the right than `X`; this is the corresponding
inequality between moment skewnesses. -/
theorem skewness_log_one_add_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 3 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hvar : 0 < Var[X; P]) :
    skewness (fun ω => Real.log (1 + X ω)) P ≤ skewness X P := by
  set Y : Ω → ℝ := fun ω => Real.log (1 + X ω) with hYdef
  have hXm := hX.aestronglyMeasurable
  have hYm : AEStronglyMeasurable Y P := aestronglyMeasurable_log_one_add hXm
  have hY : MemLp Y 3 P := hX.of_le hYm (by
    filter_upwards [h0] with ω hω
    simp only [hYdef, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hω]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + X ω by linarith)
    linarith)
  have hX2 : MemLp X 2 P := hX.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY.mono_exponent (by norm_num)
  have hexpY : ∀ᵐ ω ∂P, Real.exp (Y ω) = 1 + X ω := by
    filter_upwards [h0] with ω hω
    exact Real.exp_log (by linarith)
  have hvarY : 0 < Var[Y; P] := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
    have hae := ae_eq_integral_of_variance_eq_zero hY2 h.symm
    have hXc : ∀ᵐ ω ∂P, X ω = Real.exp (P[Y]) - 1 := by
      filter_upwards [hae, hexpY] with ω hω hω'
      rw [← hω, hω']
      ring
    have : Var[X; P] = 0 := by
      rw [variance_congr hXc, variance_eq_integral aemeasurable_const]
      simp
    linarith
  have hmX : 0 ≤ P[X] := integral_nonneg_of_ae h0
  have hmY : 0 ≤ P[Y] := integral_nonneg_of_ae (by
    filter_upwards [h0] with ω hω
    exact Real.log_nonneg (by linarith))
  set mY := P[Y] with hmYdef
  set mX := P[X] with hmXdef
  set sY := √(Var[Y; P]) with hsYdef
  set sX := √(Var[X; P]) with hsXdef
  have hsY : 0 < sY := Real.sqrt_pos.mpr hvarY
  have hsX : 0 < sX := Real.sqrt_pos.mpr hvar
  have hsY2 : sY ^ 2 = Var[Y; P] := Real.sq_sqrt hvarY.le
  have hsX2 : sX ^ 2 = Var[X; P] := Real.sq_sqrt hvar.le
  set U : Ω → ℝ := fun ω => (Y ω - mY) / sY with hUdef
  set h : ℝ → ℝ := fun u => (Real.exp (mY + sY * u) - 1 - mX) / sX with hhdef
  have hhU : ∀ᵐ ω ∂P, h (U ω) = (X ω - mX) / sX := by
    filter_upwards [hexpY] with ω hω
    simp only [hhdef, hUdef]
    rw [show mY + sY * ((Y ω - mY) / sY) = Y ω by field_simp; ring, hω]
    ring
  -- standardized moments
  have hU3 : MemLp U 3 P := ((hY.sub (memLp_const mY)).const_mul sY⁻¹).ae_eq
    (Eventually.of_forall fun ω => by simp [hUdef, div_eq_inv_mul])
  have hV3' : MemLp (fun ω => (X ω - mX) / sX) 3 P :=
    ((hX.sub (memLp_const mX)).const_mul sX⁻¹).ae_eq
      (Eventually.of_forall fun ω => by simp [div_eq_inv_mul])
  have hV3 : MemLp (fun ω => h (U ω)) 3 P := hV3'.ae_eq (by
    filter_upwards [hhU] with ω hω
    exact hω.symm)
  have hint1 (W : Ω → ℝ) (m s : ℝ) (hW : Integrable W P) (hm : P[W] = m) :
      P[fun ω => (W ω - m) / s] = 0 := by
    rw [integral_div, integral_sub hW (integrable_const m), hm]
    simp
  have hint2 (W : Ω → ℝ) (hW : MemLp W 2 P) (s : ℝ) (hs : s ^ 2 = Var[W; P]) (hs0 : 0 < s) :
      P[fun ω => ((W ω - P[W]) / s) ^ 2] = 1 := by
    simp only [div_pow]
    rw [integral_div, ← variance_eq_integral hW.aestronglyMeasurable.aemeasurable, ← hs]
    exact div_self (by positivity)
  have hEU : P[U] = 0 := hint1 Y mY sY (hY.integrable (by norm_num)) rfl
  have hEV : P[fun ω => h (U ω)] = 0 := by
    rw [integral_congr_ae hhU]
    exact hint1 X mX sX (hX.integrable (by norm_num)) rfl
  have hEU2 : P[fun ω => U ω ^ 2] = 1 := hint2 Y hY2 sY hsY2 hsY
  have hEV2 : P[fun ω => h (U ω) ^ 2] = 1 := by
    rw [integral_congr_ae (hhU.mono fun ω hω => by rw [hω])]
    exact hint2 X hX2 sX hsX2 hsX
  -- the transformation and its sign pattern
  have hh : StrictMono h := fun a b hab => by
    simp only [hhdef]
    gcongr
  have hD : ConvexOn ℝ univ (fun u => h u - u) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have key := convexOn_exp.2 (mem_univ (mY + sY * x)) (mem_univ (mY + sY * y)) ha hb hab
    simp only [smul_eq_mul] at key ⊢
    have harg : a * (mY + sY * x) + b * (mY + sY * y) = mY + sY * (a * x + b * y) := by
      linear_combination mY * hab
    rw [harg] at key
    simp only [hhdef]
    have hdiff : a * ((Real.exp (mY + sY * x) - 1 - mX) / sX - x) +
        b * ((Real.exp (mY + sY * y) - 1 - mX) / sX - y) -
        ((Real.exp (mY + sY * (a * x + b * y)) - 1 - mX) / sX - (a * x + b * y)) =
        (a * Real.exp (mY + sY * x) + b * Real.exp (mY + sY * y) -
          Real.exp (mY + sY * (a * x + b * y))) / sX := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      field_simp
      ring
    have : 0 ≤ (a * Real.exp (mY + sY * x) + b * Real.exp (mY + sY * y) -
        Real.exp (mY + sY * (a * x + b * y))) / sX := div_nonneg (by linarith) hsX.le
    linarith
  have hlo : BddBelow {u | h u - u < 0} := by
    refine ⟨-(1 + mX) / sX, fun u hu => ?_⟩
    simp only [mem_ofPred_eq, hhdef] at hu
    by_contra hcon
    rw [not_le] at hcon
    have hpos : 0 < Real.exp (mY + sY * u) := Real.exp_pos _
    have : -(1 + mX) / sX < (Real.exp (mY + sY * u) - 1 - mX) / sX := by
      gcongr
      linarith
    linarith
  have hhi : BddAbove {u | h u - u < 0} := by
    refine ⟨max 1 (2 * (sX + mX) / sY ^ 2), fun u hu => ?_⟩
    simp only [mem_ofPred_eq, hhdef] at hu
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨hu1, hu2⟩ := hcon
    rw [div_lt_iff₀ (by positivity)] at hu2
    have ht : 0 ≤ mY + sY * u := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg ht
    have hsu : 0 ≤ sY * u := by positivity
    have hsq : (sY * u) ^ 2 ≤ (mY + sY * u) ^ 2 := by nlinarith
    have hbig : sX * u ≤ Real.exp (mY + sY * u) - 1 - mX := by nlinarith
    have : u ≤ (Real.exp (mY + sY * u) - 1 - mX) / sX := by
      rw [le_div_iff₀ hsX]
      linarith
    linarith
  obtain ⟨x₁, x₂, hpos, hneg⟩ := exists_sign_quadratic_of_convexOn hD hlo hhi
  have hmain := integral_pow_three_le_integral_comp_pow_three hh
    (fun x hx => hpos x (by simpa using hx)) (fun x hx => hneg x (by simpa using hx)) hU3 hV3
    (by rw [hEV, hEU]) (by rw [hEV2, hEU2])
  -- the skewnesses are the standardized third moments
  have hskY : skewness Y P = P[fun ω => U ω ^ 3] := by
    simp only [skewness, hUdef, div_pow]
    rw [integral_div]
  have hskX : skewness X P = P[fun ω => h (U ω) ^ 3] := by
    rw [integral_congr_ae (hhU.mono fun ω hω => by rw [hω])]
    simp only [skewness, div_pow]
    rw [integral_div]
  rw [hskY, hskX]
  exact hmain

end ProbabilityTheory
