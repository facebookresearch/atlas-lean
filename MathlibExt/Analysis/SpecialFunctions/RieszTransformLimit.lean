/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Order.Filter.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Existence of the Riesz transforms of $C^1_K$ functions

Let $K(y)=\langle v,y\rangle/\|y\|^{d+1}$ on a $d$-dimensional real inner product space. For
$0<\varepsilon<1<N$ with $N$ large, the truncated integral of $f(x-y)K(y)$ over
$\varepsilon<\|y\|<N$ splits into $\int_{\varepsilon<\|y\|<1}(f(x-y)-f(x))K(y)\,dy$, the term
$f(x)\int_{\varepsilon<\|y\|<1}K$, which vanishes because $K$ is odd, and an integral over
$\|y\|\ge1$ that does not depend on $N$. Since $f$ is Lipschitz, the first integrand is at most a
constant times $\|y\|^{1-d}$, which is integrable near $0$, so dominated convergence applies as
$\varepsilon\to0^+$.
-/

public section

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace RieszTransformLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Riesz kernel `⟪v, y⟫ / ‖y‖ ^ (d + 1)`. -/
private noncomputable def kernel (v y : E) : ℝ := ⟪v, y⟫ / ‖y‖ ^ (Module.finrank ℝ E + 1)

private theorem kernel_neg (v y : E) : kernel v (-y) = -kernel v y := by
  simp [kernel, inner_neg_right, neg_div]

private theorem measurable_kernel [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable (kernel v) := by
  unfold kernel; fun_prop

private theorem abs_kernel_le (v y : E) :
    |kernel v y| ≤ ‖v‖ * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [kernel, inner_zero_right, zero_div, abs_zero]; positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [kernel, abs_div, abs_of_pos (pow_pos hy' _), div_le_iff₀ (pow_pos hy' _),
    Real.rpow_neg hy'.le, Real.rpow_natCast, pow_succ]
  calc |⟪v, y⟫| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
    _ = ‖v‖ * (‖y‖ ^ Module.finrank ℝ E)⁻¹ * (‖y‖ ^ Module.finrank ℝ E * ‖y‖) := by
      field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Riesz transforms of $C^1$ functions with compact support exist.** Let $E$ be a real inner
product space of finite dimension $d$ with a Haar measure, let $f\colon E\to\mathbb R$ be
continuously differentiable with compact support, and let $v,x\in E$. Then
$\int_{\varepsilon<\|y\|<N}f(x-y)\,\frac{\langle v,y\rangle}{\|y\|^{d+1}}\,dy$ converges as
$\varepsilon\to0^+$ and $N\to\infty$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.9, p. 367, on $\mathbb R^n$ with $v$ a coordinate vector,
https://bass.math.uconn.edu/. The statement for an arbitrary vector $v$ on a finite-dimensional
inner product space and the proof are derived here. -/
theorem exists_tendsto_integral_riesz {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (v x : E) :
    ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ y in {y : E | p.1 < ‖y‖ ∧ ‖y‖ < p.2},
      f (x - y) * (⟪v, y⟫ / ‖y‖ ^ (Module.finrank ℝ E + 1)) ∂μ)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  set d := Module.finrank ℝ E
  set K := kernel v
  change ∃ L, Tendsto (fun p : ℝ × ℝ ↦ ∫ y in {y : E | p.1 < ‖y‖ ∧ ‖y‖ < p.2},
    f (x - y) * K y ∂μ) _ _
  -- the trivial space
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
    have : {y : E | p.1 < ‖y‖ ∧ ‖y‖ < p.2} = ∅ := by
      ext y; simp [Subsingleton.elim y 0, not_lt.mpr (le_of_lt hp.1)]
    rw [this, Measure.restrict_empty, integral_zero_measure]
  -- Lipschitz bound and support of `f`
  obtain ⟨Lf, hLf⟩ := hf.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hf0 : ∀ z, R₀ < ‖z‖ → f z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport
    fun h ↦ by have := hR₀ h; rw [mem_closedBall, dist_zero_right] at this; linarith
  obtain ⟨Cf, hCf⟩ := hsupp.exists_bound_of_continuous hf.continuous
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hKm := measurable_kernel (E := E) v
  have hfm : Measurable fun y ↦ f (x - y) := hf.continuous.measurable.comp (by fun_prop)
  set F : E → ℝ := fun y ↦ f (x - y) * K y
  set g : E → ℝ := fun y ↦ (f (x - y) - f x) * K y
  have hFm : Measurable F := hfm.mul hKm
  have hgm : Measurable g := (hfm.sub measurable_const).mul hKm
  -- integrability near the origin
  have hg_bound : ∀ y, ‖g y‖ ≤ (Lf * ‖v‖) * ‖y‖ ^ (-((d : ℝ) - 1)) := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [g, K, kernel, inner_zero_right, zero_div, mul_zero, norm_zero]; positivity
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 : |f (x - y) - f x| ≤ Lf * ‖y‖ := by
      have := hLf.dist_le_mul (x - y) x
      simpa [Real.dist_eq, dist_eq_norm] using this
    rw [Real.norm_eq_abs, abs_mul]
    calc |f (x - y) - f x| * |K y| ≤ (Lf * ‖y‖) * (‖v‖ * ‖y‖ ^ (-(d : ℝ))) :=
          mul_le_mul h1 (abs_kernel_le v y) (abs_nonneg _) (by positivity)
      _ = (Lf * ‖v‖) * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [show -((d : ℝ) - 1) = 1 + -(d : ℝ) by ring, Real.rpow_add hy', Real.rpow_one]
          ring
  have hgint : IntegrableOn g (ball 0 1) μ :=
    integrableOn_ball_of_norm_le_rpow hd (α := (d : ℝ) - 1) (by linarith) (ae_of_all _ hg_bound)
      hgm.aestronglyMeasurable
  -- the outer part
  set R₁ := ‖x‖ + R₀
  have hFout : ∀ y, R₁ < ‖y‖ → F y = 0 := fun y hy ↦ by
    have : R₀ < ‖x - y‖ := by
      have h := norm_sub_norm_le y x
      have h' : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
      simp only [R₁] at hy
      linarith
    simp [F, hf0 _ this]
  set Out : E → ℝ := {y : E | 1 ≤ ‖y‖}.indicator F
  have hOut : Integrable Out μ := by
    refine Integrable.mono' ((integrableOn_const (C := Cf * ‖v‖)
      (measure_closedBall_lt_top (x := (0 : E)) (r := R₁)).ne).integrable_indicator
      measurableSet_closedBall) (hFm.indicator (measurableSet_le measurable_const
        measurable_norm)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp only [Out]
    by_cases h1 : 1 ≤ ‖y‖
    · by_cases h2 : ‖y‖ ≤ R₁
      · rw [indicator_of_mem (show y ∈ {y : E | 1 ≤ ‖y‖} from h1),
          indicator_of_mem (show y ∈ closedBall (0 : E) R₁ by simpa using h2)]
        rw [Real.norm_eq_abs, abs_mul]
        have hk : |K y| ≤ ‖v‖ := by
          refine (abs_kernel_le v y).trans ?_
          have : ‖y‖ ^ (-(d : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos h1 (by simp)
          nlinarith [norm_nonneg v]
        exact mul_le_mul (by simpa using hCf (x - y)) hk (abs_nonneg _) hCf0
      · rw [indicator_of_mem (show y ∈ {y : E | 1 ≤ ‖y‖} from h1), hFout y (not_le.mp h2),
          norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
    · rw [indicator_of_notMem (show y ∉ {y : E | 1 ≤ ‖y‖} from h1), norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
  -- the kernel integrates to zero on symmetric shells
  have hodd : ∀ ε, 0 < ε → ∫ y in {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}, K y ∂μ = 0 := by
    intro ε hε
    set S := {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
    rw [← integral_indicator hS]
    have h := integral_neg_eq_self (S.indicator K) μ
    have hneg : (fun y ↦ S.indicator K (-y)) = fun y ↦ -S.indicator K y := by
      ext y
      by_cases hy : y ∈ S
      · have : -y ∈ S := by simpa [S] using hy
        rw [indicator_of_mem this, indicator_of_mem hy]; exact kernel_neg v y
      · have : -y ∉ S := by simpa [S] using hy
        rw [indicator_of_notMem this, indicator_of_notMem hy, neg_zero]
    rw [hneg, integral_neg] at h
    linarith
  -- the inner part converges by dominated convergence
  set A : ℝ → ℝ := fun ε ↦ ∫ y in {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}, g y ∂μ
  set A₀ := ∫ y, {y : E | 0 < ‖y‖ ∧ ‖y‖ < 1}.indicator g y ∂μ
  have hA : Tendsto A (𝓝[>] 0) (𝓝 A₀) := by
    have hS (ε : ℝ) : MeasurableSet {y : E | ε < ‖y‖ ∧ ‖y‖ < 1} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    simp only [A, ← integral_indicator (hS _)]
    refine tendsto_integral_filter_of_dominated_convergence ((ball (0 : E) 1).indicator
      fun y ↦ ‖g y‖) (Eventually.of_forall fun ε ↦ (hgm.indicator (hS ε)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun y ↦ ?_) (IntegrableOn.integrable_indicator
        (f := fun y ↦ ‖g y‖) hgint.norm measurableSet_ball) (ae_of_all _ fun y ↦ ?_)
    · by_cases hy : y ∈ {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}
      · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ ball (0 : E) 1 by simpa using hy.2)]
      · rw [indicator_of_notMem hy, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    · rcases eq_or_ne y 0 with rfl | hy
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [indicator_of_notMem (show (0 : E) ∉ {y : E | 0 < ‖y‖ ∧ ‖y‖ < 1} by simp),
          indicator_of_notMem (show (0 : E) ∉ {y : E | ε < ‖y‖ ∧ ‖y‖ < 1} by
            simp only [mem_ofPred_eq, norm_zero, not_and, not_lt]; intro h; linarith)]
      · have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hy'] with ε hε
        by_cases h1 : ‖y‖ < 1
        · rw [indicator_of_mem (show y ∈ {y : E | ε < ‖y‖ ∧ ‖y‖ < 1} from ⟨hε.2, h1⟩),
            indicator_of_mem (show y ∈ {y : E | 0 < ‖y‖ ∧ ‖y‖ < 1} from ⟨hy', h1⟩)]
        · rw [indicator_of_notMem (show y ∉ {y : E | ε < ‖y‖ ∧ ‖y‖ < 1} from fun h ↦ h1 h.2),
            indicator_of_notMem (show y ∉ {y : E | 0 < ‖y‖ ∧ ‖y‖ < 1} from fun h ↦ h1 h.2)]
  -- the splitting identity
  refine ⟨A₀ + ∫ y, Out y ∂μ, ?_⟩
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ A p.1 + ∫ y, Out y ∂μ) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (A₀ + ∫ y, Out y ∂μ)) := (hA.comp tendsto_fst).add_const _
  refine hlim.congr' ?_
  filter_upwards [prod_mem_prod (inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT one_pos))
    (eventually_gt_atTop (max 1 R₁))] with p hp
  obtain ⟨hε0, hε1⟩ : 0 < p.1 ∧ p.1 < 1 := ⟨hp.1.1, hp.1.2.2⟩
  have hN : max 1 R₁ < p.2 := hp.2
  set S := {y : E | p.1 < ‖y‖ ∧ ‖y‖ < p.2}
  set S₁ := {y : E | p.1 < ‖y‖ ∧ ‖y‖ < 1}
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hS₁m : MeasurableSet S₁ := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hgS₁ : IntegrableOn g S₁ μ := hgint.mono_set fun y hy ↦ by simpa using hy.2
  have hKS₁ : IntegrableOn K S₁ μ := by
    refine Integrable.mono' (integrableOn_const (C := ‖v‖ * p.1 ^ (-(d : ℝ)))
      ((measure_mono (fun y (hy : y ∈ S₁) ↦ show y ∈ ball (0 : E) 1 by simpa using hy.2)).trans_lt
        measure_ball_lt_top).ne) hKm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS₁m fun y hy ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_kernel_le v y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.rpow_le_rpow_of_nonpos hε0 hy.1.le (by simp)
  have hpt : S.indicator F = fun y ↦ S₁.indicator g y + Out y + f x * S₁.indicator K y := by
    ext y
    by_cases h1 : y ∈ S₁
    · have hyS : y ∈ S := ⟨h1.1, h1.2.trans (lt_of_le_of_lt (le_max_left _ _) hN)⟩
      have hnot : ¬ 1 ≤ ‖y‖ := not_le.mpr h1.2
      rw [indicator_of_mem hyS, indicator_of_mem h1, indicator_of_mem h1,
        show Out y = 0 from indicator_of_notMem hnot _]
      simp only [F, g]; ring
    · rw [indicator_of_notMem h1, indicator_of_notMem h1, mul_zero, zero_add, add_zero]
      by_cases h2 : 1 ≤ ‖y‖
      · rw [show Out y = F y from indicator_of_mem h2 _]
        by_cases h3 : ‖y‖ < p.2
        · rw [indicator_of_mem (show y ∈ S from ⟨lt_of_lt_of_le hε1 h2, h3⟩)]
        · rw [indicator_of_notMem (show y ∉ S from fun h ↦ h3 h.2), hFout y (by
            linarith [le_max_right 1 R₁, not_lt.mp h3])]
      · have : y ∉ S := fun h ↦ h1 ⟨h.1, not_le.mp h2⟩
        rw [indicator_of_notMem this, show Out y = 0 from indicator_of_notMem h2 _]
  change A p.1 + ∫ y, Out y ∂μ = ∫ y in S, F y ∂μ
  rw [← integral_indicator hSm, hpt]
  beta_reduce
  have i1 : Integrable (S₁.indicator g) μ := hgS₁.integrable_indicator hS₁m
  have i2 : Integrable (fun y ↦ f x * S₁.indicator K y) μ :=
    (hKS₁.integrable_indicator hS₁m).const_mul _
  rw [integral_add (f := fun y ↦ S₁.indicator g y + Out y) (i1.add hOut) i2,
    integral_add i1 hOut, integral_const_mul, integral_indicator hS₁m,
    integral_indicator hS₁m, hodd _ hε0, mul_zero, add_zero]

end RieszTransformLimit
