/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Laplace roots and geometric renewal series

For a strictly positive random lifetime the Laplace transform takes every value in `(0,1)`
exactly once on the positive half-line. A geometric leading term in a lineage transform
contributes an explicit rational term to its binary renewal sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace ProbabilityTheory

private lemma integrable_neg_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {g : ℝ} (hg : 0 ≤ g) : Integrable (fun ω => exp (-g * X ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hx] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hω)

/-- **Strict decrease of the lifetime Laplace transform.**
For a measurable, almost surely strictly positive real random variable on a probability space,
`g ↦ E[exp(-gX)]` is strictly decreasing on `[0,∞)`.
Sources: Louhichi and Ycart, arXiv:1307.0343, Theorem 1.1, equation (1.2); derived here. -/
theorem strictAntiOn_mgf_neg_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, 0 < X ω) :
    StrictAntiOn (fun g => mgf X μ (-g)) (Ici 0) := by
  intro a ha b hb hab
  have hi := fun {g : ℝ} (hg : 0 ≤ g) => integrable_neg_exp hm (hx.mono fun _ h => h.le) hg
  have hlt : ∀ᵐ ω ∂μ, exp (-b * X ω) < exp (-a * X ω) :=
    hx.mono fun _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hab) h)
  have hle := hlt.mono fun _ h => h.le
  refine (integral_mono_ae (hi hb) (hi ha) hle).lt_of_ne ?_
  intro he
  have heq := (integral_eq_iff_of_ae_le (hi hb) (hi ha) hle).mp he
  obtain ⟨ω, h₁, h₂⟩ := (hlt.and heq).exists
  exact h₁.ne h₂

/-- **Unique positive Laplace root.**
For a measurable, almost surely strictly positive real random variable on a probability space
and `0 < q < 1`, exactly one `g > 0` satisfies `E[exp(-gX)] = q`. No moment assumption is needed.
Sources: Louhichi and Ycart, arXiv:1307.0343, Theorem 1.1, equation (1.2) (`q = 1/2`);
other levels derived here. -/
theorem existsUnique_pos_mgf_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, 0 < X ω)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ∃! g : ℝ, 0 < g ∧ mgf X μ (-g) = q := by
  have bound (g : ℝ) (hg : 0 ≤ g) : ∀ᵐ ω ∂μ, ‖exp (-g * X ω)‖ ≤ 1 := by
    filter_upwards [hx] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hω.le)
  have hz : Tendsto (fun g : ℝ => mgf X μ (-g)) atTop (𝓝 0) := by
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun g : ℝ => exp (-g * X ω)) atTop (𝓝 0) := by
      filter_upwards [hx] with ω hω
      simpa only [Function.comp_def, neg_mul, id_eq] using
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hω)
    simpa only [mgf, integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
        (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono bound)
        (integrable_const _) hlim
  obtain ⟨b, hb, hbq⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hz.eventually_lt_const hq₀)).exists
  have hc : ContinuousOn (fun g => mgf X μ (-g)) (Icc 0 b) := by
    intro g _
    apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    · exact .of_forall fun _ => by fun_prop
    · exact eventually_mem_nhdsWithin.mono fun y hy => bound y hy.1
    · exact integrable_const _
    · exact .of_forall fun ω => (show Continuous (fun y : ℝ => exp (-y * X ω)) by
        fun_prop).continuousAt.continuousWithinAt
  obtain ⟨g, hg, he⟩ := intermediate_value_Icc' hb hc
    (show q ∈ Icc (mgf X μ (-b)) (mgf X μ (-0)) from ⟨hbq.le, by simpa using hq₁.le⟩)
  have hpos : 0 < g := hg.1.lt_of_ne fun e => by
    subst g
    have he' : (1 : ℝ) = q := by simpa using he
    exact hq₁.ne' he'
  refine ⟨g, ⟨hpos, he⟩, fun y hy => ?_⟩
  exact (strictAntiOn_mgf_neg_of_pos hm hx).injOn hy.1.le hpos.le (hy.2.trans he.symm)

/-- **Sum of a binary renewal series with a geometric leading term.**
Suppose the generation `n+1` coefficient is `A * L^(n+1) + r n`, `0 ≤ 2L < 1`, and the
weighted errors `2^n * r n` are absolutely summable with sum `R`. The full weighted series is
absolutely summable with sum `A*L/(1-2L) + R`. For real series, `HasSum` is unconditional;
Definition 3.3(3) instead takes partial sums in generation order.
Sources: Louhichi and Ycart, arXiv:1307.0343, equations (3.3)–(3.5), geometric summation. -/
theorem hasSum_binary_renewal_of_geometric {a r : ℕ → ℝ} {A L R : ℝ}
    (ha : ∀ n, a n = A * L ^ (n + 1) + r n) (h₀ : 0 ≤ 2 * L) (h₁ : 2 * L < 1)
    (hr : HasSum (fun n => 2 ^ n * r n) R) :
    HasSum (fun n => 2 ^ n * a n) (A * L / (1 - 2 * L) + R) := by
  convert ((hasSum_geometric_of_lt_one h₀ h₁).mul_left (A * L)).add hr using 1
  · funext n
    simp only [ha, pow_succ, mul_pow]
    ring
  · rw [div_eq_mul_inv]

/-- **Convergence criterion for a binary renewal series.**
Suppose the generation `n+1` coefficient is `A * L^(n+1) + r n`, the weighted remainder
`2^n * r n` is absolutely summable, `A ≠ 0`, and `L ≥ 0`. The weighted coefficient series is
absolutely summable iff `2L < 1`. Both sums here are unconditional, not generation-ordered.
Sources: Louhichi and Ycart, arXiv:1307.0343, observation following Definition 3.3;
the nonvanishing of the leading coefficient is explicit here. -/
theorem summable_binary_renewal_iff {a r : ℕ → ℝ} {A L : ℝ}
    (ha : ∀ n, a n = A * L ^ (n + 1) + r n) (hA : A ≠ 0) (hL : 0 ≤ L)
    (hr : Summable (fun n => 2 ^ n * r n)) :
    (Summable fun n => 2 ^ n * a n) ↔ 2 * L < 1 := by
  have hg : 0 ≤ 2 * L := mul_nonneg (by norm_num) hL
  constructor
  · intro hs
    by_cases hz : L = 0
    · simp [hz]
    have hcoeff : Summable (fun n : ℕ => A * L * (2 * L) ^ n) := by
      apply (hs.sub hr).congr
      intro n
      simp only [ha, pow_succ, mul_pow]
      ring
    have hgeom := (summable_mul_left_iff (mul_ne_zero hA hz)).mp hcoeff
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg] using
      summable_geometric_iff_norm_lt_one.mp hgeom
  · intro h
    exact (hasSum_binary_renewal_of_geometric ha hg h hr.hasSum).summable

/-- **Abel residue of the geometric part of the binary renewal transform.**
Let `ν > 0`, `2 L(ν) = 1`, let `L` have derivative `d < 0` at `ν`, and let `A` be continuous
at `ν`. As `h` decreases to zero, `h/(ν+h)` times the geometric sum
`A(ν+h) L(ν+h)/(1-2L(ν+h))` tends to `-A(ν)/(4νd)`.
Sources: Louhichi and Ycart, arXiv:1307.0343, equations (3.5) and (3.9); geometric part only. -/
theorem tendsto_binary_renewal_residue {A L : ℝ → ℝ} {ν d : ℝ} (hν : 0 < ν)
    (hroot : 2 * L ν = 1) (hL : HasDerivAt L d ν) (hd : d < 0) (hA : ContinuousAt A ν) :
    Tendsto (fun h : ℝ => h / (ν + h) * (A (ν + h) * L (ν + h) / (1 - 2 * L (ν + h))))
      (𝓝[>] 0) (𝓝 (-A ν / (4 * ν * d))) := by
  let D (h : ℝ) := h⁻¹ * (L (ν + h) - L ν)
  have hD : Tendsto D (𝓝[>] 0) (𝓝 d) := hL.tendsto_slope_zero_right
  have hshift : Tendsto (fun h : ℝ => ν + h) (𝓝[>] 0) (𝓝 ν) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    simpa only [add_zero] using hi.const_add ν
  have hquot := ((hA.tendsto.comp hshift).mul (hL.continuousAt.tendsto.comp hshift)).neg.div
    (hshift.mul (tendsto_const_nhds.mul hD)) (mul_ne_zero hν.ne' (mul_ne_zero two_ne_zero hd.ne))
  have hval : -(A ν * L ν) / (ν * (2 * d)) = -A ν / (4 * ν * d) := by
    rw [show L ν = 1 / 2 by linarith]
    ring
  rw [← hval]
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi 0), hD.eventually_ne hd.ne] with h hh hdiff
  change -(A (ν + h) * L (ν + h)) / ((ν + h) * (2 * D h)) = _
  have hh' : 0 < h := hh
  have hdelta : L (ν + h) - L ν ≠ 0 := fun e => hdiff (by simp [D, e])
  have hden : 1 - 2 * L (ν + h) ≠ 0 := fun e => hdelta (by linarith)
  have hnh := (add_pos hν hh').ne'
  have hslope : 2 * D h * h = -(1 - 2 * L (ν + h)) := calc
    2 * D h * h = 2 * (L (ν + h) - L ν) := by
      dsimp [D]
      field_simp [hh'.ne']
    _ = _ := by linarith
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero hnh (mul_ne_zero two_ne_zero hdiff))
    (mul_ne_zero hnh hden)).2
  linear_combination (-(ν + h) * (A (ν + h) * L (ν + h))) * hslope

end ProbabilityTheory
