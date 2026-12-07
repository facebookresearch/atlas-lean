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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Basic

/-!
# Variance and skewness of `log (1 + X)`

For a nonnegative random variable `X`, the transform `log (1 + X)` used on count data damps the
variance and reduces the skewness, strictly unless `X` takes at most two values:

* `variance_log_one_add_le`, `variance_log_one_add_lt`: `Var (log (1 + X)) ≤ Var X`, strictly
  when `Var X > 0`, since `x ↦ log (1 + x)` is a contraction of `[0, ∞)`;
* `variance_log_one_add_le_mul`: `Var (log (1 + X)) ≤ 4 (1 + log (1 + m)²) Var X / (1 + m)²`
  with `m = E X`;
* `variance_log_one_add_poissonMeasure_pos`, `tendsto_variance_log_one_add_poissonMeasure`,
  `not_exists_variance_log_one_add_poissonMeasure_eq_const`: for a Poisson count `N` of mean
  `r`, whose variance is `r`, the variance of `log (1 + N)` is positive for `r > 0` and tends to
  `0` as `r → ∞`, so it is not constant in the mean;
* `skewness_log_one_add_le`, `skewness_log_one_add_lt`: for `X ≥ 0` in `L³`, the skewness of
  `log (1 + X)` is at most that of `X`, and strictly smaller unless `X` takes at most two values
  almost surely; for a two-point distribution the two are equal. The inequality is the
  third-moment case of van Zwet (1964), Theorem 2.2.1, for `φ y = exp y - 1`.

The core of the last results is `integral_pow_three_le_integral_comp_pow_three` (and its strict
form `integral_pow_three_lt_integral_comp_pow_three`): if `V = h U` with `h` strictly
increasing, `h x - x` changing sign as a quadratic `(x - x₁) (x - x₂)` does, and `U`, `V` have
the same first two moments, then `E U³ ≤ E V³`, since the cubic `Q` with
`Q' x = (x - x₁) (x - x₂)` satisfies `Q u ≤ Q (h u)` for every `u`, strictly where `h u ≠ u`.

## References

* W. R. van Zwet, *Convex Transformations of Random Variables*, Mathematical Centre Tracts 7,
  Mathematisch Centrum, Amsterdam, 1964, Theorem 2.2.1.
* A. Eberl and B. Klar, *On the skewness order of van Zwet and Oja*, Math. Methods Statist. 28
  (2019), no. 4, 262–278, which states van Zwet's Theorem 2.2.1.
* M. D. Luecken and F. J. Theis, *Current best practices in single-cell RNA-seq analysis: a
  tutorial*, Mol. Syst. Biol. 15 (2019), e8746, "Normalization".
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Real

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

end Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- The square of `log (1 + x) - log (1 + m)` is at most `(1 + log (1 + m)²)` times the square of
-- `2 (x - m) / (1 + m)`, for `x, m ≥ 0`.
private lemma sq_log_one_add_sub_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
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

private lemma aestronglyMeasurable_log_one_add {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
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
        exact sq_le_sq.mpr (Real.abs_log_one_add_sub_log_one_add_le hω hm)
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
    exact sq_le_sq.mpr (Real.abs_log_one_add_sub_log_one_add_le hω hm)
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
      have := Real.abs_log_one_add_sub_log_one_add_lt hω0 hm hne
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
`centralMoment X 3 μ = E (X - E X)³` divided by the cube `√(Var X)³` of its standard deviation.
It is `0` when the variance is `0`, as Mathlib's variance is for an almost everywhere strongly
measurable `X` outside `L²` under a finite measure. -/
noncomputable def skewness (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 3 μ / √(Var[X; μ]) ^ 3

private lemma integrable_pow_three_of_memLp [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : MemLp U 3 P) : Integrable (fun ω => U ω ^ 3) P := by
  have hU' : MemLp U ((3 : ℕ) : ℝ≥0∞) P := by simpa using hU
  refine (hU'.integrable_norm_pow (by norm_num)).mono' (hU.aestronglyMeasurable.pow 3)
    (Eventually.of_forall fun ω => ?_)
  simp [norm_pow]

-- The cubic whose derivative is `(x - x₁) * (x - x₂)`.
private noncomputable def cubicQ (x₁ x₂ x : ℝ) : ℝ :=
  x ^ 3 / 3 - (x₁ + x₂) / 2 * x ^ 2 + x₁ * x₂ * x

-- `Q u < Q (h u)` wherever `h u ≠ u`, when `h` is strictly increasing and `h x - x` has the sign
-- of `(x - x₁) * (x - x₂)`. Writing `a`, `b` for `u` and `h u` in increasing order and `m` for
-- their midpoint, `Q b - Q a = (b - a) * (p m + (b - a) ^ 2 / 12)` with
-- `p x = (x - x₁) * (x - x₂)`; `p m ≥ 0` when `u < h u`, and `p ≤ 0` on `(h u, u)` otherwise.
private lemma cubicQ_lt_cubicQ_of_ne {h : ℝ → ℝ} (hh : StrictMono h) {x₁ x₂ : ℝ}
    (hpos : ∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂))
    (hneg : ∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0) {u : ℝ} (hu : h u ≠ u) :
    cubicQ x₁ x₂ u < cubicQ x₁ x₂ (h u) := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · -- `h u < u`: the points `x`, `y` at an eighth from either end of `(h u, u)`
    set a := h u
    set b := u
    have hx : h ((7 * a + b) / 8) < (7 * a + b) / 8 :=
      (hh (show (7 * a + b) / 8 < b by linarith)).trans (by linarith)
    have hy : h ((a + 7 * b) / 8) < (a + 7 * b) / 8 :=
      (hh (show (a + 7 * b) / 8 < b by linarith)).trans (by linarith)
    have px := hneg _ hx
    have py := hneg _ hy
    have key : cubicQ x₁ x₂ b - cubicQ x₁ x₂ a = (b - a) *
        ((((7 * a + b) / 8 - x₁) * ((7 * a + b) / 8 - x₂) +
          ((a + 7 * b) / 8 - x₁) * ((a + 7 * b) / 8 - x₂)) / 2 -
            9 * (b - a) ^ 2 / 64 + (b - a) ^ 2 / 12) := by
      simp only [cubicQ]
      ring
    have hL : 0 < b - a := by linarith
    have hin : (((7 * a + b) / 8 - x₁) * ((7 * a + b) / 8 - x₂) +
        ((a + 7 * b) / 8 - x₁) * ((a + 7 * b) / 8 - x₂)) / 2 -
          9 * (b - a) ^ 2 / 64 + (b - a) ^ 2 / 12 < 0 := by nlinarith
    have := mul_neg_of_pos_of_neg hL hin
    linarith
  · -- `u < h u`: the midpoint `m` of `(u, h u)` has `m < h m`
    set a := u
    set b := h u
    have hm : (a + b) / 2 < h ((a + b) / 2) :=
      (show (a + b) / 2 < b by linarith).trans (hh (show a < (a + b) / 2 by linarith))
    have pm := hpos _ hm
    have key : cubicQ x₁ x₂ b - cubicQ x₁ x₂ a = (b - a) *
        (((a + b) / 2 - x₁) * ((a + b) / 2 - x₂) + (b - a) ^ 2 / 12) := by
      simp only [cubicQ]
      ring
    have hL : 0 < b - a := by linarith
    have := mul_pos hL (show 0 < ((a + b) / 2 - x₁) * ((a + b) / 2 - x₂) + (b - a) ^ 2 / 12 by
      positivity)
    linarith

private lemma cubicQ_le_cubicQ {h : ℝ → ℝ} (hh : StrictMono h) {x₁ x₂ : ℝ}
    (hpos : ∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂))
    (hneg : ∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0) (u : ℝ) :
    cubicQ x₁ x₂ u ≤ cubicQ x₁ x₂ (h u) := by
  by_cases hu : h u = u
  · rw [hu]
  · exact (cubicQ_lt_cubicQ_of_ne hh hpos hneg hu).le

private lemma integral_cubicQ [IsProbabilityMeasure P] (x₁ x₂ : ℝ) {W : Ω → ℝ}
    (hW : MemLp W 3 P) :
    Integrable (fun ω => cubicQ x₁ x₂ (W ω)) P ∧ P[fun ω => cubicQ x₁ x₂ (W ω)] =
      P[fun ω => W ω ^ 3] / 3 - (x₁ + x₂) / 2 * P[fun ω => W ω ^ 2] + x₁ * x₂ * P[W] := by
  have i1 : Integrable W P := hW.integrable (by norm_num)
  have i2 : Integrable (fun ω => W ω ^ 2) P :=
    (hW.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have i3 : Integrable (fun ω => W ω ^ 3) P := integrable_pow_three_of_memLp hW
  have j1 : Integrable (fun ω => W ω ^ 3 / 3 - (x₁ + x₂) / 2 * W ω ^ 2) P :=
    (i3.div_const 3).sub (i2.const_mul _)
  have j2 : Integrable (fun ω => x₁ * x₂ * W ω) P := i1.const_mul _
  refine ⟨j1.add j2, ?_⟩
  simp only [cubicQ]
  rw [integral_add j1 j2, integral_sub (i3.div_const 3) (i2.const_mul _), integral_div,
    integral_const_mul, integral_const_mul]

/-- **Third moments under an increasing transformation.** Let `h : ℝ → ℝ` be strictly
increasing, and let `x₁`, `x₂` be such that `0 ≤ (x - x₁) * (x - x₂)` wherever `x < h x` and
`(x - x₁) * (x - x₂) ≤ 0` wherever `h x < x`. If `U` and `h ∘ U` are in `L³` on a probability
space and have the same mean and the same second moment, then `E U³ ≤ E (h U)³`. -/
theorem integral_pow_three_le_integral_comp_pow_three [IsProbabilityMeasure P] {U : Ω → ℝ}
    {h : ℝ → ℝ} (hh : StrictMono h) {x₁ x₂ : ℝ}
    (hpos : ∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂))
    (hneg : ∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0)
    (hU : MemLp U 3 P) (hV : MemLp (fun ω => h (U ω)) 3 P)
    (h1 : P[fun ω => h (U ω)] = P[U])
    (h2 : P[fun ω => h (U ω) ^ 2] = P[fun ω => U ω ^ 2]) :
    P[fun ω => U ω ^ 3] ≤ P[fun ω => h (U ω) ^ 3] := by
  obtain ⟨iQU, eQU⟩ := integral_cubicQ (P := P) x₁ x₂ hU
  obtain ⟨iQV, eQV⟩ := integral_cubicQ (P := P) x₁ x₂ hV
  have hmono := integral_mono iQU iQV fun ω => cubicQ_le_cubicQ hh hpos hneg (U ω)
  rw [eQU, eQV, h1, h2] at hmono
  linarith

/-- **Third moments under an increasing transformation, strictly.** Under the hypotheses of
`integral_pow_three_le_integral_comp_pow_three`, if moreover `h (U ω) ≠ U ω` on a set of positive
probability, then `E U³ < E (h U)³`. -/
theorem integral_pow_three_lt_integral_comp_pow_three [IsProbabilityMeasure P] {U : Ω → ℝ}
    {h : ℝ → ℝ} (hh : StrictMono h) {x₁ x₂ : ℝ}
    (hpos : ∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂))
    (hneg : ∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0)
    (hU : MemLp U 3 P) (hV : MemLp (fun ω => h (U ω)) 3 P)
    (h1 : P[fun ω => h (U ω)] = P[U])
    (h2 : P[fun ω => h (U ω) ^ 2] = P[fun ω => U ω ^ 2])
    (hne : ¬ ∀ᵐ ω ∂P, h (U ω) = U ω) :
    P[fun ω => U ω ^ 3] < P[fun ω => h (U ω) ^ 3] := by
  obtain ⟨iQU, eQU⟩ := integral_cubicQ (P := P) x₁ x₂ hU
  obtain ⟨iQV, eQV⟩ := integral_cubicQ (P := P) x₁ x₂ hV
  set F : Ω → ℝ := fun ω => cubicQ x₁ x₂ (h (U ω)) - cubicQ x₁ x₂ (U ω) with hF
  have hF0 : 0 ≤ᵐ[P] F := Eventually.of_forall fun ω => by
    simp only [hF, Pi.zero_apply, sub_nonneg]
    exact cubicQ_le_cubicQ hh hpos hneg (U ω)
  have hpos' : 0 < P[F] := by
    rw [integral_pos_iff_support_of_nonneg_ae hF0 (iQV.sub iQU), pos_iff_ne_zero]
    intro hzero
    apply hne
    rw [measure_eq_zero_iff_ae_notMem] at hzero
    filter_upwards [hzero] with ω hω
    by_contra hneq
    exact hω (ne_of_gt (sub_pos.mpr (cubicQ_lt_cubicQ_of_ne hh hpos hneg hneq)))
  rw [hF, integral_sub iQV iQU, eQU, eQV, h1, h2] at hpos'
  linarith

private lemma exists_sign_quadratic_of_convexOn {D : ℝ → ℝ} (hD : ConvexOn ℝ univ D)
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

-- A strictly convex function on `ℝ` vanishes at most at two points.
private lemma exists_zeros_subset_pair_of_strictConvexOn {D : ℝ → ℝ}
    (hD : StrictConvexOn ℝ univ D) : ∃ a b : ℝ, ∀ u, D u = 0 → u = a ∨ u = b := by
  have three (p q r : ℝ) (hpq : p < q) (hqr : q < r) (hp : D p = 0) (hq : D q = 0)
      (hr : D r = 0) : False := by
    have := hD.lt_on_openSegment (mem_univ p) (mem_univ r) (hpq.trans hqr).ne
      (by rw [openSegment_eq_Ioo (hpq.trans hqr)]; exact ⟨hpq, hqr⟩)
    rw [hp, hq, hr, max_self] at this
    exact lt_irrefl 0 this
  have distinct (p q r : ℝ) (hp : D p = 0) (hq : D q = 0) (hr : D r = 0) (hpq : p ≠ q)
      (hqr : q ≠ r) (hpr : p ≠ r) : False := by
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hqr with h2 | h2 <;>
      rcases lt_or_gt_of_ne hpr with h3 | h3
    · exact three p q r h1 h2 hp hq hr
    · linarith
    · exact three p r q h3 h2 hp hr hq
    · exact three r p q h3 h1 hr hp hq
    · exact three q p r h1 h3 hq hp hr
    · exact three q r p h2 h3 hq hr hp
    · linarith
    · exact three r q p h2 h1 hr hq hp
  by_cases h1 : ∃ a, D a = 0
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ b, D b = 0 ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := h2
      refine ⟨a, b, fun u hu => ?_⟩
      by_contra hcon
      push Not at hcon
      exact distinct a b u ha hb hu hba.symm (Ne.symm hcon.2) (Ne.symm hcon.1)
    · push Not at h2
      exact ⟨a, a, fun u hu => Or.inl (by by_contra hne; exact hne (h2 u hu))⟩
  · push Not at h1
    exact ⟨0, 0, fun u hu => absurd hu (h1 u)⟩

-- An almost surely constant variable has skewness `0`.
private lemma skewness_eq_zero_of_ae_eq_const [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ}
    (hZ : ∀ᵐ ω ∂P, Z ω = c) : skewness Z P = 0 := by
  have hEZ : P[Z] = c := by
    rw [integral_congr_ae hZ]
    simp
  have hcm : centralMoment Z 3 P = 0 := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply]
    rw [integral_eq_zero_of_ae]
    filter_upwards [hZ] with ω hω
    simp [hω, hEZ]
  simp [skewness, hcm]

-- The standardization behind `skewness_log_one_add_le` and `skewness_log_one_add_lt`: with
-- `U` the standardized `log (1 + X)`, the standardized `X` is `h U` for the strictly increasing
-- and strictly convex `h u = (exp (E Y + σ_Y u) - 1 - E X) / σ_X`.
private lemma skewness_log_one_add_aux [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 3 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hvar : 0 < Var[X; P]) :
    ∃ (U : Ω → ℝ) (h : ℝ → ℝ) (x₁ x₂ a b c d : ℝ), StrictMono h ∧
      (∀ x, x < h x → 0 ≤ (x - x₁) * (x - x₂)) ∧ (∀ x, h x < x → (x - x₁) * (x - x₂) ≤ 0) ∧
      MemLp U 3 P ∧ MemLp (fun ω => h (U ω)) 3 P ∧
      P[fun ω => h (U ω)] = P[U] ∧ P[fun ω => h (U ω) ^ 2] = P[fun ω => U ω ^ 2] ∧
      skewness (fun ω => Real.log (1 + X ω)) P = P[fun ω => U ω ^ 3] ∧
      skewness X P = P[fun ω => h (U ω) ^ 3] ∧
      (∀ u, h u = u → u = a ∨ u = b) ∧ (∀ᵐ ω ∂P, X ω = c + d * h (U ω)) := by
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
  have hh : StrictMono h := fun a b hab => by
    simp only [hhdef]
    gcongr
  have hD : StrictConvexOn ℝ univ (fun u => h u - u) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hne : mY + sY * x ≠ mY + sY * y := by
      intro heq
      exact hxy (mul_left_cancel₀ hsY.ne' (by linarith))
    have key := strictConvexOn_exp.2 (mem_univ (mY + sY * x)) (mem_univ (mY + sY * y)) hne ha hb
      hab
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
    have : 0 < (a * Real.exp (mY + sY * x) + b * Real.exp (mY + sY * y) -
        Real.exp (mY + sY * (a * x + b * y))) / sX := div_pos (by linarith) hsX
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
  obtain ⟨x₁, x₂, hpos, hneg⟩ := exists_sign_quadratic_of_convexOn hD.convexOn hlo hhi
  obtain ⟨a, b, hab⟩ := exists_zeros_subset_pair_of_strictConvexOn hD
  have hskY : skewness Y P = P[fun ω => U ω ^ 3] := by
    simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, hUdef, div_pow]
    rw [integral_div]
  have hskX : skewness X P = P[fun ω => h (U ω) ^ 3] := by
    rw [integral_congr_ae (hhU.mono fun ω hω => by rw [hω])]
    simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, div_pow]
    rw [integral_div]
  refine ⟨U, h, x₁, x₂, a, b, mX, sX, hh, fun x hx => hpos x (by simpa using hx),
    fun x hx => hneg x (by simpa using hx), hU3, hV3, by rw [hEV, hEU], by rw [hEV2, hEU2], hskY,
    hskX, fun u hu => hab u (by simp [hu]), ?_⟩
  filter_upwards [hhU] with ω hω
  rw [hω]
  field_simp
  ring

/-- **`log (1 + X)` does not increase the skewness.** For a random variable `X ≥ 0` in `L³` on a
probability space, the skewness of `log (1 + X)` is at most that of `X`; both are `0` when the
variance of `X` is `0`. Equality can hold, as for every two-point distribution;
`skewness_log_one_add_lt` gives strict inequality for every `X` that does not take at most two
values almost surely. Van Zwet (1964), Theorem 2.2.1, shows that a convex, non-decreasing,
non-constant transformation does not decrease the standardized odd central moments; this is its
third-moment case for the convex increasing `φ y = exp y - 1`, as `X = φ (log (1 + X))`. -/
theorem skewness_log_one_add_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 3 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    skewness (fun ω => Real.log (1 + X ω)) P ≤ skewness X P := by
  rcases (variance_nonneg X P).lt_or_eq with hvar | hvar
  · obtain ⟨U, h, x₁, x₂, -, -, -, -, hh, hpos, hneg, hU3, hV3, h1, h2, hskY, hskX, -, -⟩ :=
      skewness_log_one_add_aux hX h0 hvar
    rw [hskY, hskX]
    exact integral_pow_three_le_integral_comp_pow_three hh hpos hneg hU3 hV3 h1 h2
  · have hae := ae_eq_integral_of_variance_eq_zero (hX.mono_exponent (by norm_num)) hvar.symm
    rw [skewness_eq_zero_of_ae_eq_const hae,
      skewness_eq_zero_of_ae_eq_const (c := Real.log (1 + P[X])) (by
        filter_upwards [hae] with ω hω
        rw [hω])]

/-- **`log (1 + X)` reduces the skewness strictly unless `X` takes at most two values.** For a
random variable `X ≥ 0` in `L³` on a probability space that is not almost surely equal to one of
two values (`X ω = a ∨ X ω = b`), the skewness of `log (1 + X)` is strictly smaller than that of
`X`. -/
theorem skewness_log_one_add_lt [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 3 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (htwo : ∀ a b : ℝ, ¬ ∀ᵐ ω ∂P, X ω = a ∨ X ω = b) :
    skewness (fun ω => Real.log (1 + X ω)) P < skewness X P := by
  have hvar : 0 < Var[X; P] := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h => htwo (P[X]) (P[X]) ?_
    filter_upwards [ae_eq_integral_of_variance_eq_zero (hX.mono_exponent (by norm_num))
      h.symm] with ω hω
    exact Or.inl hω
  obtain ⟨U, h, x₁, x₂, a, b, c, d, hh, hpos, hneg, hU3, hV3, h1, h2, hskY, hskX, hfix, hXU⟩ :=
    skewness_log_one_add_aux hX h0 hvar
  rw [hskY, hskX]
  refine integral_pow_three_lt_integral_comp_pow_three hh hpos hneg hU3 hV3 h1 h2 fun hall => ?_
  apply htwo (c + d * a) (c + d * b)
  filter_upwards [hall, hXU] with ω hω hωX
  rcases hfix (U ω) hω with hua | hub
  · left
    rw [hωX, hω, hua]
  · right
    rw [hωX, hω, hub]

end ProbabilityTheory
