/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.ExtremalFoldGraphs

/-!
# Lyapunov gap at a concave fold

The input is geometric: ordered, parameter-monotone extremal invariant graphs in a closed strip
and regularity of the time maps. In particular neither an exponent sign nor convergence of an
invariant graph is part of the hypotheses. The smooth case uses precritical signs on *both*
branches; equality of the critical graphs alone would not imply neutrality.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace SkewProduct

/-- Regular extremal branches of a scalar fold at `c`, sampled at time `t₁`, satisfy:
Each base time map preserves `μ`.
The fibre strip is closed a.e.
For each time, the fibre map is jointly continuous at each critical strip point a.e.
On one common set of full `μ`-measure, for every pair of real parameters `b ≤ b'`, the chosen
sections satisfy `lo b θ ≤ lo b' θ` and `hi b' θ ≤ hi b θ`. The null set does not depend on
either parameter; this includes comparisons at `c`.
Every critical invariant section in the strip lies a.e. between them.
The lower section is strictly below the upper a.e. for parameters sufficiently close below `c`.
On a left neighborhood including `c`, both sections are measurable and invariant in the strip;
the sampled maps are a.e. strictly concave between them and differentiable with positive
endpoint derivatives. Both endpoint log derivatives are a.e. strongly measurable there and
bounded in absolute value a.e. by a common integrable envelope.
The sampled derivative is jointly continuous at each critical graph point a.e.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
 early-warning signals in population dynamics*, Theorems 2.2, 2.5 and proof of 4.1,
 arXiv:1904.06507v2. -/
structure FoldBranches {Ω τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : τ → Ω → Ω)
    (f : ℝ → τ → Ω → ℝ → ℝ) (t₁ : τ) (I : Ω → Set ℝ) (c : ℝ) (lo hi : ℝ → Ω → ℝ) : Prop where
  preserves : ∀ t, MeasurePreserving (T t) μ μ
  closedStrip : ∀ᵐ θ ∂μ, IsClosed (I θ)
  continuousFibre : ∀ t, ∀ᵐ θ ∂μ, ∀ x ∈ I θ,
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 t θ p.2) (c, x)
  monotoneBranches : ∀ᵐ θ ∂μ, Monotone (fun b ↦ lo b θ) ∧ Antitone (fun b ↦ hi b θ)
  extremal : ∀ ψ, IsInvariantGraphIn μ T (f c) I ψ → ∀ᵐ θ ∂μ, lo c θ ≤ ψ θ ∧ ψ θ ≤ hi c θ
  separatedBefore : ∀ᶠ b in 𝓝[<] c, ∀ᵐ θ ∂μ, lo b θ < hi b θ
  regular : ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ᶠ b in 𝓝[≤] c,
    IsInvariantGraphIn μ T (f b) I (lo b) ∧ IsInvariantGraphIn μ T (f b) I (hi b) ∧
    Measurable (lo b) ∧ Measurable (hi b) ∧
    (∀ φ ∈ ({lo b, hi b} : Set (Ω → ℝ)),
      AEStronglyMeasurable (fun θ ↦ Real.log (deriv (f b t₁ θ) (φ θ))) μ ∧
      ∀ᵐ θ ∂μ, |Real.log (deriv (f b t₁ θ) (φ θ))| ≤ B θ) ∧
    ∀ᵐ θ ∂μ, StrictConcaveOn ℝ (Icc (lo b θ) (hi b θ)) (f b t₁ θ) ∧
      DifferentiableAt ℝ (f b t₁ θ) (lo b θ) ∧ DifferentiableAt ℝ (f b t₁ θ) (hi b θ) ∧
      0 < deriv (f b t₁ θ) (lo b θ) ∧ 0 < deriv (f b t₁ θ) (hi b θ)
  continuousDerivative : ∀ φ ∈ ({lo c, hi c} : Set (Ω → ℝ)), ∀ᵐ θ ∂μ,
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (f p.1 t₁ θ) p.2) (c, φ θ)

/-- The upper and lower sampled exponents converge to their critical values as `b` tends to `c`
from below. Their critical values distinguish the two geometries.
Assume the base carries a probability measure.
Assume `FoldBranches`: monotone extremal invariant sections in a closed strip, regular
strictly concave fibre maps and integrably dominated logarithmic endpoint derivatives.
If the lower graph is strictly below the upper a.e. at `c`, the upper exponent is strictly
negative and the lower strictly positive. If they coincide a.e., both exponents are zero.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
 early-warning signals in population dynamics*, Theorem 4.1 and (39), arXiv:1904.06507v2. -/
theorem FoldBranches.lyapunovGap {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : τ → Ω → Ω} {f : ℝ → τ → Ω → ℝ → ℝ} {t₁ : τ}
    {I : Ω → Set ℝ} {c : ℝ} {lo hi : ℝ → Ω → ℝ} (h : FoldBranches μ T f t₁ I c lo hi) :
    let rateS := fun b ↦ graphExponent μ (f b t₁) (hi b)
    let rateU := fun b ↦ graphExponent μ (f b t₁) (lo b)
    Tendsto rateS (𝓝[<] c) (𝓝 (rateS c)) ∧ Tendsto rateU (𝓝[<] c) (𝓝 (rateU c)) ∧
      ((∀ᵐ θ ∂μ, lo c θ < hi c θ) → rateS c < 0 ∧ 0 < rateU c) ∧
      (lo c =ᵐ[μ] hi c → rateS c = 0 ∧ rateU c = 0) := by
  dsimp only
  obtain ⟨B, hB, hr⟩ := h.regular
  have hrc := mem_of_mem_nhdsWithin (show c ∈ Iic c from le_rfl) hr
  have hr' := hr.filter_mono (nhdsWithin_mono c Iio_subset_Iic_self)
  have hG := tendsto_extremal_graphs h.preserves h.closedStrip (hr'.mono fun _ a ↦ ⟨a.1, a.2.1⟩)
    h.continuousFibre h.monotoneBranches h.extremal
  have hE (φ : ℝ → Ω → ℝ) (hφ : ∀ b, φ b ∈ ({lo b, hi b} : Set (Ω → ℝ)))
      (hL : ∀ᵐ θ ∂μ, Tendsto (fun b ↦ φ b θ) (𝓝[<] c) (𝓝 (φ c θ)))
      (hn : ∀ᵐ θ ∂μ, 0 < deriv (f c t₁ θ) (φ c θ)) :=
    tendsto_graphExponent (f := fun b ↦ f b t₁) (φ := φ) (c := c) (l := 𝓝[<] c)
      (tendsto_id.mono_left nhdsWithin_le_nhds) hL (h.continuousDerivative _ (hφ c))
      (hn.mono fun _ hx ↦ hx.ne') (hr'.mono fun b a ↦ (a.2.2.2.2.1 _ (hφ b)).1)
      (hr'.mono fun b a ↦ (a.2.2.2.2.1 _ (hφ b)).2) hB
  have hs := hE hi (by simp) (hG.mono fun _ a ↦ a.2) (hrc.2.2.2.2.2.mono fun _ a ↦ a.2.2.2.2)
  have hu := hE lo (by simp) (hG.mono fun _ a ↦ a.1) (hrc.2.2.2.2.2.mono fun _ a ↦ a.2.2.2.1)
  have signs : ∀ᶠ b in 𝓝[≤] c, (∀ᵐ θ ∂μ, lo b θ < hi b θ) →
      graphExponent μ (f b t₁) (hi b) < 0 ∧ 0 < graphExponent μ (f b t₁) (lo b) := by
    filter_upwards [hr] with b r
    intro hlt
    obtain ⟨hl, hh, ml, mh, hlog, hd⟩ := r
    apply graphExponent_signs_of_strictConcave (h.preserves t₁) ml mh
    · exact (hl.2.2 t₁).and (hh.2.2 t₁)
    · filter_upwards [hlt, hd] with θ hx ⟨hc, dl, du, _, hp⟩ using ⟨hx, hc, dl, du, hp⟩
    · have hlogl := hlog (lo b) (by simp)
      exact hB.mono' hlogl.1 (by simpa only [Real.norm_eq_abs] using hlogl.2)
    · have hlogu := hlog (hi b) (by simp)
      exact hB.mono' hlogu.1 (by simpa only [Real.norm_eq_abs] using hlogu.2)
  refine ⟨hs, hu, mem_of_mem_nhdsWithin (show c ∈ Iic c from le_rfl) signs, fun heq ↦ ?_⟩
  have hs' := signs.filter_mono (nhdsWithin_mono c Iio_subset_Iic_self)
  have hpre := (hs'.and h.separatedBefore).mono fun _ a ↦ a.1 a.2
  have he : graphExponent μ (f c t₁) (lo c) = graphExponent μ (f c t₁) (hi c) :=
    integral_congr_ae (heq.mono fun θ hx ↦ by dsimp only; rw [hx])
  have hpos := ge_of_tendsto hu (hpre.mono fun _ a ↦ a.2.le)
  have hneg := le_of_tendsto hs (hpre.mono fun _ a ↦ a.1.le)
  exact ⟨le_antisymm hneg (he ▸ hpos), le_antisymm (he.trans_le hneg) hpos⟩

end SkewProduct
