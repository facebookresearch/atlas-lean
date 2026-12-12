/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Pointwise regularity of a function glued along two dense sets -/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Set

private lemma eq_at_of_dense_eqOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} {x : X} {f g : X → Y} (hs : Dense s) (h : EqOn f g s)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : f x = g x := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs x)
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm.eventuallyEq_nhdsWithin)

/-- **Continuity of a function glued along two dense sets.** Let $S$ and its complement be
dense in a topological space $X$, and let $f,g:X\to Y$ be continuous at $x\in X$, with $Y$
Hausdorff. The function equal to $f$ on $S$ and $g$ elsewhere is continuous at $x$ exactly
when $f(x)=g(x)$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3,
§4.1, Exercise 4.1.5, p. 160, asks for discontinuity away from zero for the rational-square,
irrational-zero example; the general criterion is derived here. -/
theorem continuousAt_piecewise_dense_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} [DecidablePred (· ∈ s)] (hs : Dense s) (hc : Dense sᶜ)
    {f g : X → Y} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (s.piecewise f g) x ↔ f x = g x := by
  constructor
  · intro h
    exact (eq_at_of_dense_eqOn hs (s.piecewise_eqOn f g) h hf).symm.trans
      (eq_at_of_dense_eqOn hc (s.piecewise_eqOn_compl f g) h hg)
  · intro he
    have hx : s.piecewise f g x = f x := by by_cases h : x ∈ s <;> simp [piecewise, h, he]
    have h₁ := hf.continuousWithinAt.congr (s.piecewise_eqOn f g) hx
    have h₂ := hg.continuousWithinAt.congr (s.piecewise_eqOn_compl f g) (hx.trans he)
    simpa only [union_compl_self, continuousWithinAt_univ] using h₁.union h₂

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

-- A derivative estimate on a ball passes from a dense subset to the entire ball when
-- its two sides are continuous. No derivative of the branch is assumed in this direction.
private lemma transfer_derivative_from_dense {s : Set E} (hs : Dense s) {p f : E → F} {x : E}
    {L : E →L[𝕜] F} (h : HasFDerivAt p L x) (hf : Continuous f) (he : EqOn p f s)
    (hx : p x = f x) : HasFDerivAt f L x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hasFDerivAt_iff_isLittleO.mp h).bound hc)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r, hr, fun y hy => ?_⟩
  let A := {z : E | ‖f z - f x - L (z - x)‖ ≤ c * ‖z - x‖}
  have hA : IsClosed A := isClosed_le
    ((hf.sub continuous_const).sub (L.continuous.comp (continuous_id.sub continuous_const))).norm
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hsub : Metric.ball x r ∩ s ⊆ A := by
    intro z hz
    simpa only [A, mem_ofPred_eq, he hz.2, hx] using hball hz.1
  exact closure_minimal hsub hA (Metric.isOpen_ball.inter_closure ⟨hy, hs y⟩)

/-- **A dense piecewise function has a derivative exactly when both branches match.**
Let $E$ be a seminormed space and $F$ a normed space over the same nontrivially normed field.
Let $S\subseteq E$ be dense with dense complement and $f,g:E\to F$ continuous. Fix $x\in E$
and a continuous linear map $L:E\to F$.
The function equal to $f$ on $S$ and $g$ elsewhere has Fréchet derivative $L$ at $x$ exactly
when $f(x)=g(x)$ and both $f$ and $g$ have Fréchet derivative $L$ at $x$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §4.1,
Exercise 4.1.5, p. 160, asks for differentiability at zero when the branches are the square
on the rationals and zero on the irrationals; the two-way derivative criterion is derived here. -/
theorem hasFDerivAt_piecewise_dense_iff {s : Set E} [DecidablePred (· ∈ s)]
    (hs : Dense s) (hc : Dense sᶜ) {f g : E → F} (hf : Continuous f) (hg : Continuous g)
    {x : E} {L : E →L[𝕜] F} : HasFDerivAt (s.piecewise f g) L x ↔
      f x = g x ∧ HasFDerivAt f L x ∧ HasFDerivAt g L x := by
  constructor
  · intro h
    have h₁ := eq_at_of_dense_eqOn hs (s.piecewise_eqOn f g) h.continuousAt hf.continuousAt
    have h₂ := eq_at_of_dense_eqOn hc (s.piecewise_eqOn_compl f g) h.continuousAt hg.continuousAt
    exact ⟨h₁.symm.trans h₂, transfer_derivative_from_dense hs h hf (s.piecewise_eqOn f g) h₁,
      transfer_derivative_from_dense hc h hg (s.piecewise_eqOn_compl f g) h₂⟩
  · rintro ⟨he, h₁, h₂⟩
    have hx : s.piecewise f g x = f x := by by_cases h : x ∈ s <;> simp [piecewise, h, he]
    have h₁' := h₁.hasFDerivWithinAt.congr (s.piecewise_eqOn f g) hx
    have h₂' := h₂.hasFDerivWithinAt.congr (s.piecewise_eqOn_compl f g) (hx.trans he)
    simpa only [union_compl_self, hasFDerivWithinAt_univ] using h₁'.union h₂'

end Set
