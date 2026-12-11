/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponents of ordered invariant graphs

For a scalar skew product, the stationary mean of the logarithmic fibre derivative is the
one-step graph exponent. Strict concavity compares the two derivatives with the secant joining
ordered invariant graphs. The logarithm of that secant has zero mean even for pinched graphs:
the logarithm of their separation need not be integrable, so it must not be integrated directly.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace SkewProduct

/-- The one-step graph exponent is the integral of `log |∂ₓ f(θ, φ(θ))|` against `μ`.
For an arbitrary fibre map and section this is a totalized integral: the dynamical interpretation
requires an invariant graph over a stationary base and an integrable log derivative.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, §2.1, (18), arXiv:1904.06507. -/
noncomputable def graphExponent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ → ℝ) (φ : Ω → ℝ) : ℝ := ∫ θ, Real.log (deriv (f θ) (φ θ)) ∂μ

/-- Along a parameter filter with a countable basis, the one-step exponents converge to that of
 the limiting graph. Assume pointwise almost-everywhere convergence of the graphs, joint
 continuity of the fibre derivative at the limiting parameter and graph point almost everywhere,
 and nonvanishing there. The log derivatives along the approaching graphs must eventually be
 a.e. strongly measurable and bounded in absolute value a.e. by a common integrable function.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, proof of Theorem 4.1, arXiv:1904.06507. -/
theorem tendsto_graphExponent {Ω P : Type*} [MeasurableSpace Ω] [TopologicalSpace P]
    {μ : Measure Ω} {l : Filter P} [l.IsCountablyGenerated] {c : P}
    {f : P → Ω → ℝ → ℝ} {φ : P → Ω → ℝ} {bound : Ω → ℝ}
    (hc : Tendsto id l (𝓝 c)) (hφ : ∀ᵐ θ ∂μ, Tendsto (fun b ↦ φ b θ) l (𝓝 (φ c θ)))
    (hd : ∀ᵐ θ ∂μ, ContinuousAt (fun p : P × ℝ ↦ deriv (f p.1 θ) p.2) (c, φ c θ))
    (hn : ∀ᵐ θ ∂μ, deriv (f c θ) (φ c θ) ≠ 0)
    (hm : ∀ᶠ b in l, AEStronglyMeasurable (fun θ ↦ Real.log (deriv (f b θ) (φ b θ))) μ)
    (hb : ∀ᶠ b in l, ∀ᵐ θ ∂μ, |Real.log (deriv (f b θ) (φ b θ))| ≤ bound θ)
    (hi : Integrable bound μ) :
    Tendsto (fun b ↦ graphExponent μ (f b) (φ b)) l (𝓝 (graphExponent μ (f c) (φ c))) := by
  apply tendsto_integral_filter_of_dominated_convergence bound hm _ hi
  · filter_upwards [hφ, hd, hn] with θ hθ hdθ hnθ
    exact (Real.continuousAt_log hnθ).tendsto.comp (hdθ.tendsto.comp (hc.prodMk_nhds hθ))
  · simpa only [Real.norm_eq_abs] using hb

private theorem integral_coboundary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ}
    (hg : Measurable g) (hd : Integrable (fun x ↦ g (T x) - g x) μ) :
    ∫ x, (g (T x) - g x) ∂μ = 0 := by
  let clip (n : ℕ) (x : ℝ) := max (-(n : ℝ)) (min (n : ℝ) x)
  have hm (n : ℕ) : Measurable (fun x ↦ clip n (g x)) :=
    measurable_const.max (measurable_const.min hg)
  have hi (n : ℕ) : Integrable (fun x ↦ clip n (g x)) μ := by
    apply (integrable_const (n : ℝ)).mono' (hm n).aestronglyMeasurable
    filter_upwards with x
    simp only [clip, Real.norm_eq_abs, abs_le]
    constructor <;> grind
  have hmT (n : ℕ) : Integrable (fun x ↦ clip n (g (T x))) μ :=
    hT.integrable_comp_of_integrable (hi n)
  have hz (n : ℕ) : ∫ x, (clip n (g (T x)) - clip n (g x)) ∂μ = 0 := by
    rw [integral_sub (hmT n) (hi n), ← integral_map hT.measurable.aemeasurable
      ((hm n).aestronglyMeasurable (μ := μ.map T)), hT.map_eq, sub_self]
  have hev (a : ℝ) : ∀ᶠ n : ℕ in atTop, clip n a = a := by
    obtain ⟨N, hN⟩ := exists_nat_ge |a|
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN.trans (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)
    simp only [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  have hc : Tendsto (fun n ↦ ∫ x, (clip n (g (T x)) - clip n (g x)) ∂μ) atTop
      (𝓝 (∫ x, (g (T x) - g x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ |g (T x) - g x|)
      (fun n ↦ ((hmT n).sub (hi n)).aestronglyMeasurable) hd.abs
    · intro n
      filter_upwards with x
      change |clip n (g (T x)) - clip n (g x)| ≤ |g (T x) - g x|
      dsimp only [clip]
      generalize g (T x) = a, g x = b
      grind [abs_le, le_abs_self, neg_abs_le]
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev (g (T x)), hev (g x)] with n h1 h2
      change g (T x) - g x = clip n (g (T x)) - clip n (g x)
      rw [h1, h2]
  simpa only [hz] using (tendsto_nhds_unique hc (by simpa only [hz] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))))

private theorem integral_strict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hle := h.mono fun _ hx ↦ hx.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun heq ↦ ?_
  obtain ⟨x, hx, h'x⟩ := (h.and ((integral_eq_iff_of_ae_le hf hg hle).mp heq)).exists
  exact hx.ne h'x

/-- Two a.e. strictly ordered measurable invariant graphs have exponents of opposite signs:
 the upper one is negative and the lower one positive. The base map preserves a probability
 measure. Almost every fibre map is strictly concave on a set containing both graph points and
 differentiable at both, with positive derivative at the upper point. Both endpoint log
 derivatives are integrable. No uniform lower bound on the graph separation is needed.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, Theorems 2.2 and 2.5 (critical signs);
 the secant and truncation argument is given here. arXiv:1904.06507. -/
theorem graphExponent_signs_of_strictConcave {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ → ℝ} {lo hi : Ω → ℝ} (hl : Measurable lo) (hu : Measurable hi)
    (hinv : ∀ᵐ θ ∂μ, f θ (lo θ) = lo (T θ) ∧ f θ (hi θ) = hi (T θ))
    (hgeo : ∀ᵐ θ ∂μ, lo θ < hi θ ∧ StrictConcaveOn ℝ (Icc (lo θ) (hi θ)) (f θ) ∧
      DifferentiableAt ℝ (f θ) (lo θ) ∧ DifferentiableAt ℝ (f θ) (hi θ) ∧
      0 < deriv (f θ) (hi θ))
    (hlint : Integrable (fun θ ↦ Real.log (deriv (f θ) (lo θ))) μ)
    (huint : Integrable (fun θ ↦ Real.log (deriv (f θ) (hi θ))) μ) :
    graphExponent μ f hi < 0 ∧ 0 < graphExponent μ f lo := by
  let g θ := Real.log (hi θ - lo θ)
  have hg : Measurable g := Real.measurable_log.comp (hu.sub hl)
  have hcmp : ∀ᵐ θ ∂μ, Real.log (deriv (f θ) (hi θ)) < g (T θ) - g θ ∧
      g (T θ) - g θ < Real.log (deriv (f θ) (lo θ)) := by
    filter_upwards [hinv, hgeo] with θ ⟨hlθ, huθ⟩ ⟨hlt, hconc, hld, hud, hp⟩
    have h₁ := hconc.deriv_lt_slope (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt hud
    have h₂ := hconc.slope_lt_deriv (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt hld
    rw [slope_def_field, hlθ, huθ] at h₁ h₂
    have hpos := hp.trans h₁
    have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos
    simpa only [g, Real.log_div hnum.ne' (sub_ne_zero.mpr hlt.ne')] using
      And.intro (Real.log_lt_log hp h₁) (Real.log_lt_log hpos h₂)
  have hgdiff : Integrable (fun θ ↦ g (T θ) - g θ) μ := by
    apply (hlint.abs.add huint.abs).mono' ((hg.comp hT.measurable).sub hg).aestronglyMeasurable
    filter_upwards [hcmp] with θ ⟨h₁, h₂⟩
    change |g (T θ) - g θ| ≤ |Real.log (deriv (f θ) (lo θ))| + |Real.log (deriv (f θ) (hi θ))|
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log (deriv (f θ) (lo θ))),
      neg_abs_le (Real.log (deriv (f θ) (hi θ))), abs_nonneg (Real.log (deriv (f θ) (lo θ))),
      abs_nonneg (Real.log (deriv (f θ) (hi θ)))]
  have hz := integral_coboundary hT hg hgdiff
  exact ⟨(integral_strict huint hgdiff (hcmp.mono fun _ h ↦ h.1)).trans_eq hz,
    hz ▸ integral_strict hgdiff hlint (hcmp.mono fun _ h ↦ h.2)⟩

end SkewProduct
