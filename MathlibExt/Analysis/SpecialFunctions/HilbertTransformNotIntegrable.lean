/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Prod
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Basic
import MathlibExt.Analysis.Distribution.CauchyPrincipalValue

/-!
# The Hilbert transform of a nonnegative bump is not integrable

Let $f\ge0$ be continuous with compact support in $[-R,R]$ and not identically zero. For
$x>2R+2$ the truncated integrals $\int_{\varepsilon<|y|<N}f(x-y)/y\,dy$ stop depending on
$\varepsilon$ and $N$ once $\varepsilon<1$ and $N>x+R+1$, so the Hilbert transform is
$Hf(x)=\frac1\pi\int f(t)/(x-t)\,dt\ge\frac{\int f}{\pi(x+R)}$. That lower bound is not integrable
at infinity.
-/

public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Distribution.CauchyPrincipalValueWanted

namespace HilbertTransformNotIntegrable

/-- Any function given at each point by the Hilbert-transform limit of `f` is not integrable. -/
private theorem not_integrable_hilbertTransform {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (hpos : ∀ x, 0 ≤ f x) (hne : f ≠ 0) {H : ℝ → ℝ}
    (hH : ∀ x, Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x))) :
    ¬ Integrable H := by
  have hπ := Real.pi_pos
  have hfc : Continuous f := hf.continuous
  -- the support lies in `[-R, R]` with `R ≥ 1`
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hzero : ∀ t, R < |t| → f t = 0 := fun t ht ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_max_left R₀ 1]
  -- the total mass is positive
  have hfint : Integrable f := hfc.integrable_of_hasCompactSupport hsupp
  have hI : 0 < ∫ t, f t := by
    rw [integral_pos_iff_support_of_nonneg hpos hfint]
    obtain ⟨t, ht⟩ : (Function.support f).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h
      exact hne h
    exact (hfc.isOpen_support).measure_pos volume ⟨t, ht⟩
  set I := ∫ t, f t
  -- the lower bound far to the right
  have hlow : ∀ x, 2 * R + 2 < x → I / (2 * Real.pi) * x⁻¹ ≤ H x := by
    intro x hx
    have hxR : R + 2 < x := by linarith
    -- the truncated integrals are eventually the full integral
    have hfull : ∀ p : ℝ × ℝ, p.1 < 1 → x + R + 1 < p.2 →
        ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y = ∫ y, f (x - y) / y := by
      intro p h1 h2
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      by_contra hfy
      have hxy : |x - y| ≤ R := not_lt.mp fun h ↦ hfy (by rw [hzero _ h, zero_div])
      rw [abs_le] at hxy
      have hy0 : 0 < y := by linarith
      exact hy ⟨by rw [abs_of_pos hy0]; linarith, by rw [abs_of_pos hy0]; linarith⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
        (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y =
          (1 / Real.pi) * ∫ y, f (x - y) / y := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      have h2 : ∀ᶠ N in (atTop : Filter ℝ), x + R + 1 < N := eventually_gt_atTop _
      filter_upwards [h1.prod_inl atTop, h2.prod_inr (𝓝[>] 0)] with p hp1 hp2
      rw [hfull p hp1 hp2]
    have hHx : H x = (1 / Real.pi) * ∫ y, f (x - y) / y :=
      tendsto_nhds_unique (hH x) (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
    -- rewrite the full integral with a continuous weight
    set g : ℝ → ℝ := fun t ↦ (max (x - t) 1)⁻¹
    have hg : Continuous g :=
      (continuous_const.sub continuous_id).max continuous_const |>.inv₀ fun t ↦
        (zero_lt_one.trans_le (le_max_right _ _)).ne'
    have hsub : ∫ y, f (x - y) / y = ∫ t, f t * g t := by
      rw [← integral_sub_left_eq_self (fun t ↦ f t * g t) volume x]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hfy : f (x - y) = 0
      · simp [hfy]
      · have hxy : |x - y| ≤ R := not_lt.mp fun h ↦ hfy (hzero _ h)
        rw [abs_le] at hxy
        simp only [g, sub_sub_cancel]
        rw [max_eq_left (by linarith), div_eq_mul_inv]
    have hfg : Integrable fun t ↦ f t * g t :=
      (hfc.mul hg).integrable_of_hasCompactSupport (hsupp.mul_right)
    have hbound : ∀ t, f t * (x + R)⁻¹ ≤ f t * g t := by
      intro t
      by_cases hft : f t = 0
      · simp [hft]
      · have ht : |t| ≤ R := not_lt.mp fun h ↦ hft (hzero _ h)
        rw [abs_le] at ht
        refine mul_le_mul_of_nonneg_left ?_ (hpos t)
        simp only [g]
        rw [max_eq_left (by linarith)]
        exact inv_anti₀ (by linarith) (by linarith)
    have hmono : I * (x + R)⁻¹ ≤ ∫ t, f t * g t := by
      rw [← integral_mul_const]
      exact integral_mono (hfint.mul_const _) hfg hbound
    rw [hHx, hsub]
    have hx0 : 0 < x := by linarith
    have hxR' : x + R ≤ 2 * x := by linarith
    calc I / (2 * Real.pi) * x⁻¹ = (1 / Real.pi) * (I * (2 * x)⁻¹) := by
          field_simp
      _ ≤ (1 / Real.pi) * (I * (x + R)⁻¹) := by
          gcongr
      _ ≤ (1 / Real.pi) * ∫ t, f t * g t := by gcongr
  -- compare with `1 / x`
  intro hint
  set X := 2 * R + 2
  have hc : 0 < I / (2 * Real.pi) := by positivity
  have h1 : IntegrableOn (fun x ↦ (I / (2 * Real.pi))⁻¹ * H x) (Ioi X) :=
    (hint.const_mul _).integrableOn
  refine not_integrableOn_Ioi_inv (a := X) (h1.mono' measurable_inv.aestronglyMeasurable ?_)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
  have hx0 : 0 < x := by have : (0 : ℝ) < X := by positivity
                         exact this.trans hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), le_inv_mul_iff₀ hc]
  exact hlow x hx

/-- **The Hilbert transform of a nonnegative $C^1_K$ function is not integrable.** Let
$f:\mathbb R\to\mathbb R$ be continuously differentiable with compact support, nonnegative and not
identically zero. Then $Hf(x)=\lim_{\varepsilon\to0,N\to\infty}\frac1\pi
\int_{\varepsilon<|y|<N}\frac{f(x-y)}{y}\,dy$ exists for every $x$, and $Hf$ is not integrable
on $\mathbb R$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.7, p. 367, with the Hilbert transform (24.6), p. 356; the existence of the limit
at every point is Proposition 24.8, p. 357, https://bass.math.uconn.edu/. The proof of
nonintegrability is derived here. -/
theorem exists_hilbertTransform_not_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (hpos : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    ∃ H : ℝ → ℝ, (∀ x, Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x))) ∧ ¬ Integrable H := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hbd {z : ℝ} (hz : f z ≠ 0) : |z| ≤ R := by
    have hz' := hR (subset_tsupport f (show z ∈ Function.support f from hz))
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz'
  have hF (x : ℝ) := cauchyPrincipalValue_exists_of_differentiable (φ := fun y : ℝ ↦ f (x - y))
      ((hf.differentiable one_ne_zero).comp
        (show Differentiable ℝ (fun y : ℝ ↦ x - y) by fun_prop))
      ((hf.continuous.integrable_of_hasCompactSupport hsupp).comp_sub_left x)
  choose L hL using hF
  set H := fun x ↦ (1 / Real.pi) * L x
  have hH (x : ℝ) : Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x)) := by
    apply (((hL x).comp tendsto_fst).const_mul (1 / Real.pi)).congr'
    filter_upwards [(eventually_gt_atTop (|x| + R)).prod_inr (𝓝[>] (0 : ℝ))] with p hp
    dsimp only [Function.comp_apply]
    congr 1
    have hS : MeasurableSet {y : ℝ | p.1 < |y| ∧ |y| < p.2} :=
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
    rw [← integral_indicator (measurableSet_le measurable_const continuous_abs.measurable),
      ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne p.1, volume.ae_ne (-p.1)] with y hne1 hne2
    by_cases hy : f (x - y) = 0
    · simp [indicator_apply, hy]
    have hN : |y| < p.2 := by
      have hb := hbd hy
      have hu : |y| ≤ |x| + |x - y| := by simpa only [sub_sub_cancel] using abs_sub x (x - y)
      linarith
    have hd : |y| ≠ p.1 := by
      rw [abs_eq_max_neg]; rw [max_def]; split <;> grind
    simp only [indicator_apply, mem_ofPred_eq, hN, and_true, le_iff_lt_or_eq, hd.symm, or_false]
  exact ⟨H, hH, not_integrable_hilbertTransform hf hsupp hpos hne hH⟩

end HilbertTransformNotIntegrable
