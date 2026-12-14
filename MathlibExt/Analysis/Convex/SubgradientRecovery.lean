/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import MathlibExt.Analysis.Convex.StrongConvexMinimizer
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema

/-!
# Recovering subgradients on a fixed diagonal

In a finite-dimensional real inner product space, perturbing the values of a function with a
supporting affine minorant transfers its contact to a convex function. The new contact and slope
have the same sum as the old pair. Only the one-sided change of relative function values on a
ball enters the displacement estimate. Applied to locally uniformly convergent convex functions,
this gives recovery of every limit contact along its own diagonal.
-/

public section

open Set Filter Metric MetaMathlibExt
open MathlibExt.Analysis.Convex.StrongConvexMinimizer
open scoped Topology InnerProductSpace

namespace MathlibExt.SubgradientRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Supports (f : E → ℝ) (x p : E) := innerSL ℝ p ∈
  convexSubdifferential (fun z ↦ (f z : EReal)) x

private lemma support_iff {f : E → ℝ} {x p : E} : Supports f x p ↔
    ∀ z, f x + ⟪p, z-x⟫_ℝ ≤ f z := by
  simp only [Supports, mem_convexSubdifferential_iff, innerSL_apply_apply, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, h⟩⟩

private lemma unique_contact {g : E → ℝ} {a x y : E} (hx : Supports g x (a - x))
    (hy : Supports g y (a - y)) : x = y := by
  have h := support_iff.mp hx y; have k := support_iff.mp hy x
  rw [show x-y = -(y-x) by abel, inner_neg_right] at k
  have sub : ⟪a-x,y-x⟫_ℝ - ⟪a-y,y-x⟫_ℝ = ‖y-x‖^2 := by
    rw [← inner_sub_left, show (a-x)-(a-y) = y-x by abel, real_inner_self_eq_norm_sq]
  have : ‖y-x‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- **Limits of moving supporting planes support the limiting function.**
Suppose real functions $g_n$ on a real inner product space converge locally uniformly to $f$,
which is continuous at $x$. If $y_n\to x$ and $q_n\to p$ and eventually $q_n$ supports $g_n$
at $y_n$, then $p$ supports $f$ at $x$. Support means a global affine lower bound with equality
at the named point. Neither convexity nor finite dimensionality is required in this direction.

Source: proved here. -/
theorem limit_support (g : ℕ → E → ℝ) (f : E → ℝ) (lim : TendstoLocallyUniformly g f atTop)
    {x p : E} (cf : ContinuousAt f x) {y q : ℕ → E} (hy : Tendsto y atTop (𝓝 x))
    (hq : Tendsto q atTop (𝓝 p)) (hs : ∀ᶠ n in atTop,
      innerSL ℝ (q n) ∈ convexSubdifferential (fun z ↦ (g n z : EReal)) (y n)) :
    innerSL ℝ p ∈ convexSubdifferential (fun z ↦ (f z : EReal)) x := by
  have L := lim.tendstoLocallyUniformlyOn (s := (univ : Set E))
  have mov := L.tendsto_comp cf.continuousWithinAt (mem_univ x) (by simpa using hy)
  apply support_iff.mpr; intro z
  exact le_of_tendsto_of_tendsto (mov.add (hq.inner (𝕜 := ℝ) (tendsto_const_nhds.sub hy)))
    (L.tendsto_at (mem_univ z)) (hs.mono fun n hn ↦ support_iff.mp hn z)

variable [FiniteDimensional ℝ E]

/-- **A local oscillation bound transfers contact without changing the sum of point and slope.**
In a finite-dimensional real inner product space let $p$ support a real function $f$ at $x$, so
$f(z)\ge f(x)+\langle p,z-x\rangle$ everywhere. Let $g$ be real-valued and convex. On the
closed ball of radius $R>0$ about $x$ suppose $(g-f)(x)-(g-f)(z)\le e<R^2$. There is exactly
one $y$ in the whole space where $x+p-y$ supports $g$; this $y$ satisfies $\|y-x\|^2\le e$.
No convexity of $f$, control outside the ball, or bound on constant offsets is necessary.

Source: proved here. -/
theorem pinned_transfer (f g : E → ℝ) (hg : ConvexOn ℝ univ g) (x p : E)
    (hx : innerSL ℝ p ∈ convexSubdifferential (fun z ↦ (f z : EReal)) x)
    {R e : ℝ} (hR : 0 < R) (he : e < R ^ 2)
    (osc : ∀ z ∈ closedBall x R, (g x - f x) - (g z - f z) ≤ e) :
    ∃ y, innerSL ℝ (x+p-y) ∈ convexSubdifferential (fun z ↦ (g z : EReal)) y ∧
      ‖y-x‖^2 ≤ e ∧ ∀ w, innerSL ℝ (x+p-w) ∈ convexSubdifferential
        (fun z ↦ (g z : EReal)) w → w = y := by
  let H z := ‖z-x‖^2/2 + (g z - ⟪p,z⟫_ℝ)
  have sc {K : Set E} (cv : Convex ℝ K) : StrongConvexOn K 1 H :=
    strongConvexOn_add_convexOn (strongConvexOn_half_sq_dist x cv)
      ((hg.subset (subset_univ _) cv).sub ((innerSL ℝ p).toLinearMap.concaveOn cv))
  have cg : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have cH : Continuous H := by dsimp [H]; fun_prop
  have xc : x ∈ closedBall x R := mem_closedBall_self hR.le
  obtain ⟨y, yc, min⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x,xc⟩ cH.continuousOn
  have growth := add_sq_le_of_isMinOn (sc (convex_closedBall x R)) yc min xc
  have support := support_iff.mp hx y; rw [inner_sub_right] at support
  have distBd : ‖y-x‖^2 ≤ e := by
    dsimp [H] at growth; rw [sub_self, norm_zero, norm_sub_rev x y] at growth
    linarith [osc y yc]
  have inside : y ∈ ball x R := by rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (y-x)]
  have allmin : IsMinOn H univ y := by
    apply isMinOn_iff.mpr; intro z _
    apply IsMinOn.of_isLocalMin_of_convex_univ (min.isLocalMin (closedBall_mem_nhds_of_mem inside))
    exact UniformConvexOn.convexOn (sc (convex_univ : Convex ℝ (univ : Set E)))
      (fun t ↦ by dsimp; positivity)
  have hy : Supports g y (x+p-y) := by
    apply support_iff.mpr; intro z
    have h := add_sq_le_of_isMinOn (sc convex_univ) (mem_univ y) allmin (mem_univ z)
    have sq := norm_add_sq_real (y-x) (z-y)
    rw [show (y-x)+(z-y)=z-x by abel] at sq
    dsimp only [H] at h
    rw [show x+p-y = p-(y-x) by abel, inner_sub_left, inner_sub_right p]
    linarith
  exact ⟨y,hy,distBd,fun w hw ↦ unique_contact hw hy⟩

/-- **Every limiting subgradient is recovered on its fixed point-plus-slope diagonal.**
Let real-valued convex functions $g_n$ on a finite-dimensional real inner product space converge
locally uniformly to $f$. A vector $p$ supports $f$ at $x$ if and only if there are $y_n\to x$
such that $x+p-y_n$ supports $g_n$ at $y_n$ for all sufficiently large $n$. In particular the
approximating slopes converge to $p$ as well, and their sums with the contact points do not drift.

Source: proved here. -/
theorem diagonal_limit_iff (g : ℕ → E → ℝ) (f : E → ℝ) (hg : ∀ n, ConvexOn ℝ univ (g n))
    (lim : TendstoLocallyUniformly g f atTop) (x p : E) :
    innerSL ℝ p ∈ convexSubdifferential (fun z ↦ (f z : EReal)) x ↔
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ n in atTop,
      innerSL ℝ (x+p-y n) ∈ convexSubdifferential (fun z ↦ (g n z : EReal)) (y n) := by
  classical
  constructor
  · intro h
    let P (n : ℕ) (y : E) := Supports (g n) y (x+p-y)
    let y n := if ex : ∃ w, P n w then Classical.choose ex else x
    have choose_eq n {w} (hw : P n w) : y n = w := by
      have ex := Exists.intro w hw
      dsimp only [y]; rw [dite_eq_left ex]; exact unique_contact (Classical.choose_spec ex) hw
    have close (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, P n (y n) ∧ dist (y n) x < r := by
      have U := (tendstoLocallyUniformly_iff_forall_isCompact.mp lim) _ (isCompact_closedBall x r)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp U (r^2/4) (by positivity)] with n hn
      have osc z (hz : z ∈ closedBall x r) : (g n x-f x)-(g n z-f z) ≤ r^2/2 := by
        have a := abs_lt.mp (hn x (mem_closedBall_self hr.le)); have b := abs_lt.mp (hn z hz)
        linarith
      obtain ⟨w, hw, bd, _⟩ := pinned_transfer f (g n) (hg n) x p h hr
        (show r^2/2 < r^2 by nlinarith [sq_pos_of_pos hr]) osc
      rw [choose_eq n hw]; refine ⟨hw,?_⟩; rw [dist_eq_norm]; nlinarith [sq_pos_of_pos hr]
    exact ⟨y, Metric.tendsto_nhds.mpr fun r hr ↦ (close r hr).mono fun _ hh ↦ hh.2,
      (close 1 zero_lt_one).mono fun _ hh ↦ hh.1⟩
  · rintro ⟨y, hy, hs⟩
    have cf := lim.continuous (Frequently.of_forall fun n ↦ continuousOn_univ.mp
      ((hg n).continuousOn isOpen_univ))
    apply limit_support g f lim cf.continuousAt hy (q := fun n ↦ x+p-y n) _ hs
    simpa using (tendsto_const_nhds (x := x+p)).sub hy

end MathlibExt.SubgradientRecovery
