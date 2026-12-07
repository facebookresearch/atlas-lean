/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Locally uniform limits of holomorphic functions of several variables

**Weierstrass convergence theorem.** Let `E` be a finite-dimensional complex normed space,
`U ⊆ E` open, and `G i : E → F`, for `i` in a filter `φ`, eventually complex differentiable on
`U`, where `F` is a complex Banach space, and suppose that `G i` converges to `f` locally
uniformly on `U`.

* If `φ` is not the bottom filter (`NeBot φ`), then `f` is complex differentiable on `U`
  (`differentiableOn_of_tendstoLocallyUniformlyOn`), hence analytic and smooth on `U`. At the
  bottom filter the hypotheses are vacuous: `f (z₁, z₂) = conj z₁` satisfies them.
* For every filter `φ`, the derivatives converge locally uniformly on `U` to the derivative of `f`
  (`tendstoLocallyUniformlyOn_fderiv`); at the bottom filter this is vacuous.

The derivatives of the differences `G i - G j` are controlled by the Cauchy estimate
`norm_fderiv_le_of_forall_mem_closedBall_norm_le`, so on a small closed ball the derivatives form a
uniform Cauchy family. Their limit is the derivative of `f`, by Mathlib's theorem on the
differentiation of uniform limits (`hasFDerivAt_of_tendstoUniformlyOnFilter`).

For maps on `ℂ`, Mathlib (as of v4.36) proves these statements as
`TendstoLocallyUniformlyOn.differentiableOn` and `TendstoLocallyUniformlyOn.deriv`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.differentiableOn_of_tendstoLocallyUniformlyOn`.
* `MathlibExt.SeveralComplexVariables.tendstoLocallyUniformlyOn_fderiv`.
* `MathlibExt.SeveralComplexVariables.analyticOnNhd_of_tendstoLocallyUniformlyOn`
  and `contDiffOn_of_tendstoLocallyUniformlyOn`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.3 (used in the proof of
  Proposition 1.3.8).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

public section

open Filter Topology Metric Set

namespace MathlibExt.SeveralComplexVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ι : Type*} {φ : Filter ι} {G : ι → E → F} {f : E → F} {U : Set E}

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- The Cauchy estimate on a ball of radius `r` inside a ball of radius `2r`. -/
private theorem norm_fderiv_le_of_mem_closedBall {g : E → F} {x w : E} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) (hxU : closedBall x (2 * r) ⊆ U)
    (hw : w ∈ closedBall x r) (hM : ∀ y ∈ closedBall x (2 * r), ‖g y‖ ≤ M) :
    ‖fderiv ℂ g w‖ ≤ M / r := by
  have hsub : closedBall w r ⊆ closedBall x (2 * r) := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall] at hw
    linarith
  exact norm_fderiv_le_of_forall_mem_closedBall_norm_le hr
    (fun y hy => (hg _ (hxU (hsub hy))).differentiableAt (hU.mem_nhds (hxU (hsub hy))))
    (fun y hy => hM y (hsub hy))

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- If `G i → f` uniformly on `closedBall x (2r) ⊆ U`, the derivatives `fderiv ℂ (G i)` form a
uniform Cauchy family on `closedBall x r`. -/
private theorem uniformCauchySeqOn_fderiv (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U)
    {x : E} {r : ℝ} (hr : 0 < r) (hxU : closedBall x (2 * r) ⊆ U)
    (hconv : TendstoUniformlyOn G f φ (closedBall x (2 * r))) :
    UniformCauchySeqOn (fun i => fderiv ℂ (G i)) φ (closedBall x r) := by
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := mem_uniformity_dist.1 hu
  have hc := hconv.uniformCauchySeqOn
  have hε' : 0 < ε * r / 2 := by positivity
  filter_upwards [hc _ (dist_mem_uniformity hε'), hG.prod_inl φ, hG.prod_inr φ] with p hp hp1 hp2
    w hw
  apply hεu
  rw [dist_eq_norm, ← fderiv_sub ((hp1 w (hxU (closedBall_subset_closedBall
      (by linarith) hw))).differentiableAt (hU.mem_nhds (hxU (closedBall_subset_closedBall
      (by linarith) hw))))
    ((hp2 w (hxU (closedBall_subset_closedBall (by linarith) hw))).differentiableAt
      (hU.mem_nhds (hxU (closedBall_subset_closedBall (by linarith) hw))))]
  have hb := norm_fderiv_le_of_mem_closedBall (g := G p.1 - G p.2) hr
    (hp1.sub hp2) hU hxU hw (M := ε * r / 2) fun y hy => by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hp y hy).le
  calc ‖fderiv ℂ (G p.1 - G p.2) w‖ ≤ ε * r / 2 / r := hb
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The pointwise limit of the derivatives, along `φ`. -/
private noncomputable def limFDeriv (φ : Filter ι) (G : ι → E → F) (w : E) : E →L[ℂ] F :=
  limUnder φ fun i => fderiv ℂ (G i) w

/-- Locally around each point of `U`, the derivatives converge uniformly to `limFDeriv`, and `f`
has derivative `limFDeriv` there. -/
private theorem exists_ball_tendstoUniformlyOn_fderiv [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧
      TendstoUniformlyOn (fun i => fderiv ℂ (G i)) (limFDeriv φ G) φ (ball x r) ∧
      ∀ w ∈ ball x r, HasFDerivAt f (limFDeriv φ G w) w := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set r := R / 3
  have hr : 0 < r := by positivity
  have hr2 : 2 * r < R := by simp only [r]; linarith
  have hxU : closedBall x (2 * r) ⊆ U := (closedBall_subset_ball hr2).trans hRU
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have hunif : TendstoUniformlyOn G f φ (closedBall x (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hxU (isCompact_closedBall _ _)
  have hcauchy := uniformCauchySeqOn_fderiv hG hU hr hxU hunif
  have hlim : ∀ w ∈ closedBall x r,
      Tendsto (fun i => fderiv ℂ (G i) w) φ (𝓝 (limFDeriv φ G w)) := fun w hw =>
    tendsto_nhds_limUnder (CompleteSpace.complete (hcauchy.cauchy_map hw))
  have hder : TendstoUniformlyOn (fun i => fderiv ℂ (G i)) (limFDeriv φ G) φ (closedBall x r) :=
    hcauchy.tendstoUniformlyOn_of_tendsto hlim
  have hballU : ball x r ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hxU)
  refine ⟨r, hr, hballU, hder.mono ball_subset_closedBall, fun w hw => ?_⟩
  have hwball : ball x r ∈ 𝓝 w := isOpen_ball.mem_nhds hw
  have hder' := tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1
    (hder.mono ball_subset_closedBall)
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := G)
    (hder'.mono_right (le_principal_iff.2 hwball)) ?_ ?_
  · filter_upwards [hG.prod_mk hwball] with q hq
    exact ((hq.1 q.2 (hballU hq.2)).differentiableAt (hU.mem_nhds (hballU hq.2))).hasFDerivAt
  · filter_upwards [hwball] with y hy
    exact hunif.tendsto_at (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))

/-- **Weierstrass convergence theorem in several variables.** Along a filter `φ` other than the
bottom filter (`NeBot φ`), a locally uniform limit, on an open set of a finite-dimensional complex
space, of eventually complex differentiable functions is complex differentiable. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) : DifferentiableOn ℂ f U := fun x hx => by
  obtain ⟨r, hr, -, -, hd⟩ := exists_ball_tendstoUniformlyOn_fderiv hconv hG hU hx
  exact (hd x (mem_ball_self hr)).differentiableAt.differentiableWithinAt

/-- **Weierstrass convergence theorem for derivatives.** Under a locally uniform limit of eventually
complex differentiable functions on an open set of a finite-dimensional complex space, the
derivatives converge locally uniformly to the derivative of the limit. -/
theorem tendstoLocallyUniformlyOn_fderiv (hconv : TendstoLocallyUniformlyOn G f φ U)
    (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun i => fderiv ℂ (G i)) (fderiv ℂ f) φ U := by
  rcases φ.eq_or_neBot with rfl | _
  · exact fun u _ x _ => ⟨univ, univ_mem, by simp⟩
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  obtain ⟨r, hr, -, hT, hd⟩ := exists_ball_tendstoUniformlyOn_fderiv hconv hG hU hx
  refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
  refine hT.congr_right fun w hw => (hd w hw).fderiv.symm

/-- Along a filter `φ` other than the bottom filter (`NeBot φ`), a locally uniform limit of
eventually complex differentiable functions on an open set of a finite-dimensional complex space
is analytic there. -/
theorem analyticOnNhd_of_tendstoLocallyUniformlyOn [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) : AnalyticOnNhd ℂ f U :=
  analyticOnNhd_of_differentiableOn hU (differentiableOn_of_tendstoLocallyUniformlyOn hconv hG hU)

/-- Along a filter `φ` other than the bottom filter (`NeBot φ`), a locally uniform limit of
eventually complex differentiable functions on an open set of a finite-dimensional complex space
is smooth there. -/
theorem contDiffOn_of_tendstoLocallyUniformlyOn [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) {n : WithTop ℕ∞} : ContDiffOn ℂ n f U :=
  (analyticOnNhd_of_tendstoLocallyUniformlyOn hconv hG hU).contDiffOn hU.uniqueDiffOn

end MathlibExt.SeveralComplexVariables
