/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Rigidity of derivatives with thin scalar ranges

A differentiable map on a connected open set is affine if every scalar measurement of its
derivative has totally disconnected range. This is a Darboux argument on line segments,
not a continuity argument for the derivative. In particular two maps whose derivative
differences take only countably many values coincide if their values and derivatives match
at one point.
-/

public section

open Set Metric Filter
open scoped Topology

namespace ThinDerivativeRange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {A : E → E →L[ℝ] F}

private theorem chord (hf : ∀ x ∈ U, HasFDerivAt f (A x) x)
    (hthin : ∀ (v : E) (L : F →L[ℝ] ℝ), IsTotallyDisconnected ((fun z => L (A z v)) '' U))
    {x y : E} (hs : segment ℝ x y ⊆ U) : f y = f x + A x (y - x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr; intro L
  let v := y - x
  let line (t : ℝ) := x + t • v
  let g (t : ℝ) := L (f (line t))
  let d (t : ℝ) := L (A (line t) v)
  have hline (t : ℝ) (ht : t ∈ Icc 0 1) : line t ∈ U := hs
    ((convex_segment (𝕜 := ℝ) x y).add_smul_sub_mem (left_mem_segment ..) (right_mem_segment ..) ht)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g (d t) t := by
    have h : HasDerivAt line v t := by simpa [line] using
      ((hasDerivAt_id (𝕜 := ℝ) t).smul_const v).const_add x
    exact HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt t (hf _ (hline t ht)) h)
  have hconn := ordConnected_Icc.image_hasDerivWithinAt (fun t ht => (hd t ht).hasDerivWithinAt)
  have hsing : (d '' Icc 0 1).Subsingleton := (hthin v L) _
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨line t, hline t ht, rfl⟩) hconn.isPreconnected
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have heq := hsing (mem_image_of_mem d (Ioo_subset_Icc_self hc))
    (mem_image_of_mem d (left_mem_Icc.mpr zero_le_one))
  have h1 : line 1 = y := by simp [line, v, add_comm x]
  simp only [sub_zero, div_one, g, h1, line, zero_smul, add_zero] at he
  simp only [d, line, zero_smul, add_zero] at heq
  rw [map_add]; change L (f y) = L (f x) + L (A x v); linarith

/-- **Thin scalar derivative ranges force a single affine map.**
Let $U$ be an open preconnected subset of a real normed space $E$, and let $f:E\to F$ have
Fréchet derivative $A(x)$ at every $x\in U$, with $F$ a real normed space. Suppose that for
each $v\in E$ and continuous linear functional $L$ on $F$, the set of values
$L(A(x)v)$ for $x\in U$ is totally disconnected. Then for any $p,y\in U$ one has
$A(y)=A(p)$ and $f(y)=f(p)+A(p)(y-p)$.

Source: proved here. -/
theorem affine_of_thin_probes (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ x ∈ U, HasFDerivAt f (A x) x)
    (hthin : ∀ (v : E) (L : F →L[ℝ] ℝ), IsTotallyDisconnected ((fun z => L (A z v)) '' U))
    {p y : E} (hp : p ∈ U) (hy : y ∈ U) : A y = A p ∧ f y = f p + A p (y - p) := by
  have local_eq (x : E) (hx : x ∈ U) : f =ᶠ[𝓝 x] fun z => f x + A x (z - x) := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact chord hf hthin (((convex_ball x r).segment_subset (mem_ball_self hr) hz).trans hb)
  have model (x z : E) : HasFDerivAt (fun w => f x + A x (w - x)) (A x) z := by
    simpa using ((A x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).const_add (f x)
  have hA {s t : E} (hs : s ∈ U) (ht : t ∈ U) : A s = A t := by
    refine hc.induction₂ (fun x z => A x = A z) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hs ht
    intro x hx
    have h := (local_eq x hx).fderiv (𝕜 := ℝ)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
    exact (model x z).fderiv.symm.trans (hz.symm.trans (hf z hzU).fderiv)
  refine ⟨hA hy hp, ?_⟩
  have hmodel (z : E) (hz : z ∈ U) : fderiv ℝ f z = fderiv ℝ (fun w => f p + A p (w - p)) z :=
    (hf z hz).fderiv.trans ((hA hz hp).trans (model p z).fderiv.symm)
  exact hU.eqOn_of_fderiv_eq hc (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z _ => (model p z).differentiableAt.differentiableWithinAt) hmodel hp (by simp) hy

/-- **Equality from a matching value and derivative when derivative differences are countable.**
Let $f,g:E\to F$ be differentiable on an open preconnected subset $U$ of a real normed
space, with values in a real normed space. Suppose $Df(x)-Dg(x)$ takes at most countably
many values as $x$ ranges over $U$. If both the values and the derivatives of the two maps
agree at a point $p\in U$, then $f=g$ throughout $U$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.8, p. 50, asks for equality of scalar maps on the full coordinate space whose derivatives
agree everywhere and whose values agree at the origin.
The countable set of derivative differences and the real normed-space domains and targets are
extensions proved here. -/
theorem eqOn_of_countable_difference {g : E → F} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g U)
    (hr : ((fun x => fderiv ℝ f x - fderiv ℝ g x) '' U).Countable) {p : E} (hp : p ∈ U)
    (h0 : f p = g p) (h1 : fderiv ℝ f p = fderiv ℝ g p) : EqOn f g U := by
  let D (x : E) := fderiv ℝ f x - fderiv ℝ g x
  have hd (x : E) (hx : x ∈ U) : HasFDerivAt (fun z => f z - g z) (D x) x :=
    ((hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt).sub
      (hg.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  intro y hy
  have hh := affine_of_thin_probes hU hc hd (fun v L => ?_) hp hy
  · simpa [D, h0, h1, sub_eq_zero] using hh.2
  · apply Set.Countable.isTotallyDisconnected
    exact (hr.image (fun A : E →L[ℝ] F => L (A v))).mono
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨D z, ⟨z, hz, rfl⟩, rfl⟩)

end ThinDerivativeRange
