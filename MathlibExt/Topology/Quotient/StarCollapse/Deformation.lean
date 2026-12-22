/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Radius
import Mathlib.Tactic

/-!
# The ambient radial deformation
-/

public noncomputable section
open Set Metric NormedSpace Topology Filter
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : E} {A : Set E}

/-- **Radial deformation from the identity to collapse by distance.**
In a real normed space, with center $a$, set $A$, and $0\le t\le1$, the map sends $x\ne a$ along
its ray from $a$ to radius $(1-t)\|x-a\|+t\,d(x,A)$ and fixes $a$.
For the empty set, the distance term is taken to be zero.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
@[expose]
def radial (a : E) (A : Set E) (t : I) (x : E) : E :=
  a + radius a A t x • normalize (x - a)

lemma radial_center (a : E) (A : Set E) (t : I) : radial a A t a = a := by simp [radial]
lemma radial_start (a : E) (A : Set E) (x : E) : radial a A 0 x = x := by
  simp [radial, radius, dist_eq_norm]

lemma on_set {x : E} (hx : x ∈ A) (t : I) :
    radial a A t x = a + (1 - (t : ℝ)) • (x - a) := by
  simp [radial, radius, infDist_zero_of_mem hx, dist_eq_norm, mul_smul]

lemma radial_dist (ha : a ∈ A) (t : I) (x : E) : dist (radial a A t x) a = radius a A t x := by
  by_cases hx : x = a
  · subst x; simp [radial_center, radius, infDist_zero_of_mem ha]
  · simp [radial, dist_eq_norm, norm_smul, abs_of_nonneg (radius_nonneg ..),
      norm_normalize (sub_ne_zero.mpr hx)]

lemma radial_direction {t : I} {x : E} (hp : 0 < radius a A t x) :
    normalize (radial a A t x - a) = normalize (x - a) := by
  simp [radial, normalize_smul_of_pos hp]

lemma radial_continuous (ha : a ∈ A) : Continuous (fun p : I × E => radial a A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr; intro p
  by_cases e : p.2 = a
  · apply Metric.continuousAt_iff'.mpr; intro ε hε
    have H : ∀ᶠ q : I × E in 𝓝 p, dist q.2 a < ε :=
      (continuous_snd.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa [e] using hε)
    filter_upwards [H] with q hq
    simpa [e, radial_center, radial_dist ha] using (radius_le ha q.1 q.2).trans_lt hq
  · have v : ContinuousAt (fun q : I × E => q.2 - a) p :=
      continuous_snd.continuousAt.sub continuousAt_const
    exact continuousAt_const.add <| (radius_continuous a A).continuousAt.smul <|
      (v.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))).smul v

lemma at_time (ha : a ∈ A) (t : I) : Continuous (radial a A t) :=
  (radial_continuous ha).comp (continuous_const.prodMk continuous_id)

lemma along_ray {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) (t : I) :
    radial a A t (a + s • u) = a + radius a A t (a + s • u) • u := by
  simp [radial, normalize_smul_of_pos hs, normalize_eq_self_of_norm_eq_one hu]

lemma at_center_iff (ha : a ∈ A) (hA : IsClosed A) (x : E) : radial a A 1 x = a ↔ x ∈ A := by
  rw [← dist_eq_zero, radial_dist ha]; simpa [radius] using (hA.mem_iff_infDist_zero ⟨a, ha⟩).symm

end Topology.StarCollapse
