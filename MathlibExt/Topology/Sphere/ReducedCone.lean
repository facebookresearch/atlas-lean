/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Category.TopCat.Basic

/-! # The reduced cone of a marked sphere is the disk, relative to the sphere

Starting at a boundary point rather than the center makes the whole marked interval collapse.
For the reverse comparison, the other endpoint of each nonconstant chord is the second
intersection in Mathlib's Euclidean sphere geometry.
-/

noncomputable section

open Metric Topology Set AffineMap
open scoped unitInterval Affine

namespace AlgebraicTopology.ReducedCone

private abbrev ballPoint {E : Type*} [MetricSpace E] {o : E} {r : ℝ} (x : sphere o r) :
    closedBall o r := ⟨x.val, sphere_subset_closedBall x.property⟩

section Chords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {o : E} {r : ℝ} (a : sphere o r)

/-- **Straight chords from a marked boundary point into the disk.**

At height $t$ and boundary point $x$, use the affine combination $(1-t)a+tx$, where $a$ is
the chosen mark on the boundary. It lies in the closed ball, depends continuously on the
pair, starts at the mark at height zero, and does not move along the marked interval.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Definition 6.34 and Proposition 6.35, printed p. 137, for the reduced cone and disk.
The affine formula is derived here. -/
@[expose] public def chordMap : C(I × sphere o r, closedBall o r) where
  toFun z := ⟨lineMap a.val z.2.val (z.1 : ℝ), (convex_closedBall o r).lineMap_mem
    (sphere_subset_closedBall a.property) (sphere_subset_closedBall z.2.property) z.1.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [lineMap_apply_module]
    fun_prop

private lemma chord_top (x : sphere o r) : chordMap a (1, x) = ballPoint x :=
  Subtype.ext (lineMap_apply_one ..)

private lemma chord_bottom (x : sphere o r) : chordMap a (0, x) = ballPoint a :=
  Subtype.ext (lineMap_apply_zero ..)

private lemma chord_axis (t : I) : chordMap a (t, a) = ballPoint a := by
  apply Subtype.ext
  change lineMap a.val a.val (t : ℝ) = a.val
  simp

private lemma apex_iff (t : I) (x : sphere o r) :
    chordMap a (t, x) = ballPoint a ↔ t = 0 ∨ x = a := by
  rw [Subtype.ext_iff]
  change lineMap a.val x.val (t : ℝ) = a.val ↔ _
  rw [lineMap_eq_left_iff]
  simp only [Subtype.ext_iff]
  tauto

/-- **Each reduced-cone height traces a sphere through the mark.**

For an original sphere of radius $r$ centered at $o$, the image of the full height-$t$ slice
is exactly the sphere of radius $tr$ centered at $(1-t)a+to$. At height zero this is just
the marked point; at height one it is the original boundary, point for point.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137, for the reduced-cone result. The slice description
is derived here using Mathlib’s image of a sphere under a homothety. -/
public theorem chordMap_slice (t : I) : Set.range (fun x : sphere o r ↦ (chordMap a (t, x)).val) =
    sphere (lineMap a.val o (t : ℝ)) ((t : ℝ) * r) := by
  change Set.range (fun x : sphere o r ↦ homothety a.val (t : ℝ) x.val) = _
  rw [← Set.image_eq_range]
  by_cases ht : (t : ℝ) = 0
  · rw [ht, zero_mul, sphere_zero, lineMap_apply_zero, homothety_zero]
    exact (show (sphere o r).Nonempty from ⟨a.val, a.property⟩).image_const _
  · exact (image_homothety_sphere o a.val r ht).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg t.property.1]; rfl)

private lemma height (t : I) (x : sphere o r) (hx : x ≠ a) :
    dist a.val (chordMap a (t, x)).val / dist a.val x.val = t.val := by
  have hd : dist a.val x.val ≠ 0 := dist_ne_zero.mpr (fun h ↦ hx (Subtype.ext h.symm))
  change dist a.val (lineMap a.val x.val (t : ℝ)) / _ = _
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg t.property.1, mul_div_cancel_right₀ _ hd]

end Chords

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o : E} {r : ℝ} (a : sphere o r)

private abbrev sph (o : E) (r : ℝ) : EuclideanGeometry.Sphere E := ⟨o, r⟩

private lemma onto : Function.Surjective (chordMap a) := by
  intro y
  let s := sph o r
  let x : sphere o r := ⟨s.secondInter a.val (y.val -ᵥ a.val), (s.secondInter_mem _).mpr a.property⟩
  obtain ⟨t, ht, he⟩ := s.wbtw_secondInter (p := a.val) (p' := y.val) a.property y.property
  exact ⟨(⟨t, ht⟩, x), Subtype.ext he⟩

private lemma recover (t : I) (x : sphere o r) (ht : t ≠ 0) (hx : x ≠ a) :
    (sph o r).secondInter a.val ((chordMap a (t, x)).val -ᵥ a.val) = x.val := by
  let s := sph o r
  change s.secondInter a.val (lineMap a.val x.val (t : ℝ) -ᵥ a.val) = x.val
  rw [lineMap_vsub_left, s.secondInter_smul _ _ (show (t : ℝ) ≠ 0 from fun h ↦ ht (Subtype.ext h))]
  have hx' : x.val ≠ a.val := fun h ↦ hx (Subtype.ext h)
  have h := (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (p := a.val) (q := x.val)
    a.property (right_mem_affineSpan_pair ℝ a.val x.val)).mpr x.property
  exact (h.resolve_left hx').symm

/-- **Exactly the reduced-cone wedge is identified by the chord map.**

Two pairs of heights and boundary points give the same point of a real inner product ball
exactly when they agree, or both lie in the union of the bottom and the marked interval.
In particular all points off that union have singleton fibers.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Definition 6.34 and Proposition 6.35, printed p. 137. The exact chord fibers are
derived here from Mathlib’s second intersection of a line with a sphere. -/
public theorem chordMap_eq_iff (z w : I × sphere o r) : chordMap a z = chordMap a w ↔ z = w ∨
    (z.1 = 0 ∨ z.2 = a) ∧ (w.1 = 0 ∨ w.2 = a) := by
  obtain ⟨t, x⟩ := z
  obtain ⟨u, y⟩ := w
  constructor
  · intro h
    by_cases hn : chordMap a (t, x) = ballPoint a
    · exact Or.inr ⟨(apex_iff ..).mp hn, (apex_iff ..).mp (h.symm.trans hn)⟩
    · left
      have nx := mt (apex_iff a t x).mpr hn
      have ny := mt (apex_iff a u y).mpr (h ▸ hn)
      have he : x = y := Subtype.ext ((recover a t x (fun k ↦ nx (.inl k))
        (fun k ↦ nx (.inr k))).symm.trans (by
          rw [h]; exact recover a u y (fun k ↦ ny (.inl k)) (fun k ↦ ny (.inr k))))
      subst y
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      apply lineMap_injective ℝ (show a.val ≠ x.val from fun k ↦ nx (.inr (Subtype.ext k.symm)))
      exact congrArg Subtype.val h
  · rintro (he | ⟨hx, hy⟩)
    · exact congrArg (chordMap a) he
    · exact ((apex_iff ..).mpr hx).trans ((apex_iff ..).mpr hy).symm

/-- **The boundary of the reduced cone in chord coordinates.**

A pair maps to the boundary of the ball exactly if its height is one, its height is zero,
or its sphere coordinate is the mark. Thus in the quotient the boundary is exactly the
height-one copy of the sphere, with the collapsed wedge at its marked point.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137, for the reduced cone. The boundary description for
the explicit homeomorphism is derived here. -/
public theorem chordMap_mem_sphere_iff (t : I) (x : sphere o r) :
    (chordMap a (t, x)).val ∈ sphere o r ↔ t = 1 ∨ t = 0 ∨ x = a := by
  constructor
  · intro hy
    let y : sphere o r := ⟨(chordMap a (t, x)).val, hy⟩
    have he : chordMap a (t, x) = chordMap a (1, y) := by rw [chord_top]
    rcases (chordMap_eq_iff a _ _).mp he with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr h.1
  · rintro (rfl | hx)
    · rw [chord_top]; exact x.property
    · rw [(apex_iff ..).mpr hx]; exact a.property

end Geometry

section Cone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o : E} {r : ℝ}

private abbrev mk (a : sphere o r) (z : I × sphere o r) :=
  Pointed.smash.mk (X := Pointed.of (0 : I)) (Y := Pointed.of a) z.1 z.2

-- Bundle the sphere-specific source as an ordinary topological space. Its underlying pointed
-- type and constructors are unchanged; there is no topology instance on bare pointed sets.
@[expose] public def coneSpace (a : sphere o r) : TopCat :=
  @TopCat.of (Pointed.smash (Pointed.of (0 : I)) (Pointed.of a)).X
    (.coinduced (fun z : I × sphere o r ↦ Pointed.smash.mk (X := Pointed.of (0 : I))
      (Y := Pointed.of a) z.1 z.2) inferInstance)

private abbrev ConeQ (a : sphere o r) := ↑(coneSpace a)

omit [InnerProductSpace ℝ E] in
private lemma qmap (a : sphere o r) : IsQuotientMap (Y := ConeQ a) (mk a) :=
  ⟨⟨rfl⟩, Pointed.smash.mk_surjective⟩

private def desc (a : sphere o r) : ConeQ a → closedBall o r :=
  (Pointed.smash.lift (X := Pointed.of (0 : I)) (Y := Pointed.of a) (Z := Pointed.of (ballPoint a))
    (fun t x ↦ chordMap a (t, x)) (chord_bottom a) (chord_axis a)).toFun

private lemma desc_mk (a : sphere o r) (z : I × sphere o r) : desc a (mk a z) = chordMap a z :=
  Pointed.smash.lift_mk _ _ _ _ _

private def equiv (a : sphere o r) : ConeQ a ≃ closedBall o r :=
  Equiv.ofBijective (desc a) ⟨by
    intro z w h
    obtain ⟨s, rfl⟩ := (qmap a).surjective z
    obtain ⟨s', rfl⟩ := (qmap a).surjective w
    rw [desc_mk, desc_mk, chordMap_eq_iff] at h
    exact Pointed.smash.mk_eq_mk_iff.mpr (h.imp_left fun he ↦ Prod.ext_iff.mp he), fun y ↦ by
      obtain ⟨z, hz⟩ := onto a y
      exact ⟨mk a z, (desc_mk a z).trans hz⟩⟩

variable [FiniteDimensional ℝ E]

/-- **The reduced cone of a marked sphere is its closed disk.**

Take the smash of the interval based at zero with a Euclidean sphere based at any point
$a$ on it. With the quotient topology this is homeomorphic to the closed ball bounded by
the sphere. The top sphere maps by the boundary inclusion, and the collapsed wedge maps to
$a$, not to the center. For $S^n$ the ball is $D^{n+1}$, including $n=0$.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, reduced-cone clause, printed p. 137. The chord normalization for an
arbitrarily centered finite-dimensional ball and marked point is derived here. -/
public def diskHomeomorph (a : sphere o r) : coneSpace a ≃ₜ closedBall o r := by
  have : CompactSpace (ConeQ a) := (qmap a).surjective.compactSpace (qmap a).continuous
  apply Continuous.homeoOfEquivCompactToT2 (f := equiv a)
  apply (qmap a).continuous_iff.mpr
  exact (chordMap a).continuous.congr (fun z ↦ (desc_mk a z).symm)

/-- **The disk homeomorphism on a reduced-cone representative.**

The class of $(t,x)$ maps to the affine chord point $(1-t)a+tx$, where $a$ is the chosen
mark. This formula determines the comparison even before taking the quotient.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137; the representative formula is derived here. -/
public theorem diskHomeomorph_mk (a : sphere o r) (t : I) (x : sphere o r) :
    diskHomeomorph a (Pointed.smash.mk (X := Pointed.of (0 : I)) (Y := Pointed.of a) t x) =
      chordMap a (t, x) := by
  exact desc_mk a (t, x)

/-- **The height-one sphere maps identically to the disk boundary.**

Each point on the sphere, taken at the top of the reduced cone, maps to that same point of
the bounding sphere. This identifies the pair consisting of the reduced cone and its top
sphere with the disk and its boundary, not just their underlying spaces.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137, for the homeomorphism; this boundary normalization
is derived here. -/
public theorem diskHomeomorph_top (a x : sphere o r) :
    (diskHomeomorph a (Pointed.smash.mk (X := Pointed.of (0 : I)) (Y := Pointed.of a) 1 x)).val =
      x.val := congrArg Subtype.val ((diskHomeomorph_mk a 1 x).trans (chord_top a x))

/-- **The vertex of the reduced cone maps to its boundary mark.**

The basepoint of the smash quotient is sent to the point of the disk at which the chords
begin. In particular this chosen homeomorphism does not send the vertex to the center of a
positive-radius disk, as the radial model of an unreduced cone would do.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Definition 6.34 and Proposition 6.35, printed p. 137; the location of the vertex in
this chord model is derived here. -/
public theorem diskHomeomorph_point (a : sphere o r) :
    (diskHomeomorph a (Pointed.smash (Pointed.of (0 : I)) (Pointed.of a)).point).val = a.val := by
  rw [Pointed.smash.point_def]
  exact congrArg Subtype.val ((diskHomeomorph_mk a 0 a).trans (chord_bottom a a))

/-- **Recovering the reduced-cone representative away from the mark.**

For any disk point $y\ne a$, continue the ray from $a$ through $y$ to its second intersection
$x$ with the sphere. The inverse homeomorphism returns the class of $(t,x)$ with height
$t=d(a,y)/d(a,x)$. This is the unique pair above $y$; the ratio is not needed at the mark.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137. The inverse formula for the reduced cone is derived
here using Mathlib’s second-intersection and line-distance results. -/
public theorem diskHomeomorph_inverse_coords (a : sphere o r) (y : closedBall o r)
    (hy : y.val ≠ a.val) : ∃ (t : I) (x : sphere o r),
      (diskHomeomorph a).symm y =
        Pointed.smash.mk (X := Pointed.of (0 : I)) (Y := Pointed.of a) t x ∧
        x.val = (⟨o, r⟩ : EuclideanGeometry.Sphere E).secondInter a.val (y.val -ᵥ a.val) ∧
        t.val = dist a.val y.val / dist a.val x.val := by
  obtain ⟨⟨t, x⟩, hx⟩ := onto a y
  have hn : chordMap a (t, x) ≠ ballPoint a := fun k ↦
    hy (congrArg Subtype.val (hx.symm.trans k))
  have hv := mt (apex_iff a t x).mpr hn
  let e : ConeQ a ≃ₜ closedBall o r := diskHomeomorph a
  refine ⟨t, x, e.symm_apply_eq.mpr ((diskHomeomorph_mk a t x).trans hx).symm, ?_, ?_⟩
  · rw [← hx]
    exact (recover a t x (fun h ↦ hv (.inl h)) (fun h ↦ hv (.inr h))).symm
  · rw [← hx]
    exact (height a t x (fun h ↦ hv (.inr h))).symm

/-- **The chord projection onto the disk has the quotient topology.**

The map from the interval times the sphere onto the ball is quotient: a subset of the disk
is open exactly when its full chord preimage is open. Its only nonsingleton fiber can be
the fiber of the marked boundary point.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=154),
§6.10, Proposition 6.35, printed p. 137; quotientness for the chord map is derived here. -/
public theorem isQuotientMap_chordMap (a : sphere o r) : IsQuotientMap (chordMap a) :=
  .of_surjective_continuous (onto a) (chordMap a).continuous

end Cone

end AlgebraicTopology.ReducedCone
