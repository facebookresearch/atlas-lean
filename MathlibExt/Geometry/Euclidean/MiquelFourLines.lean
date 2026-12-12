/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.MiquelTheorem
public import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Sphere.SecondInter

/-!
# The Miquel point of four lines

The four circumcircles cut out by four planar lines with six distinct pairwise intersections
have exactly one common point. Apply the triangle form of Miquel's theorem in two ways and use
uniqueness of the second intersection of the two shared circumcircles.

## References

* Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, §3, Facts 2–3.
* R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle
  and the Circle* (1929), §196, p. 139.
-/

public section

open scoped Affine

namespace EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Six distinct pairwise intersection points of four distinct affine lines in the Euclidean
plane. The line indices are zero-based; the subscripts on the points are one-based. -/
structure MiquelFourLines where
  /-- The intersection of the first and second lines. -/
  p12 : Plane
  /-- The intersection of the first and third lines. -/
  p13 : Plane
  /-- The intersection of the second and third lines. -/
  p23 : Plane
  /-- The intersection of the third and fourth lines. -/
  p34 : Plane
  /-- The intersection of the second and fourth lines. -/
  p24 : Plane
  /-- The intersection of the first and fourth lines. -/
  p14 : Plane
  /-- The four affine lines. -/
  lines : Fin 4 → AffineSubspace ℝ Plane
  /-- Every direction space is one-dimensional. -/
  lineDim : ∀ i, Module.finrank ℝ (lines i).direction = 1
  /-- The four lines are distinct. -/
  lineDistinct : Function.Injective lines
  /-- The six pairwise intersections are distinct. -/
  pointDistinct : Function.Injective ![p12, p13, p23, p34, p24, p14]
  /-- The intersections on the first line. -/
  onFirst : p12 ∈ lines 0 ∧ p13 ∈ lines 0 ∧ p14 ∈ lines 0
  /-- The intersections on the second line. -/
  onSecond : p12 ∈ lines 1 ∧ p23 ∈ lines 1 ∧ p24 ∈ lines 1
  /-- The intersections on the third line. -/
  onThird : p13 ∈ lines 2 ∧ p23 ∈ lines 2 ∧ p34 ∈ lines 2
  /-- The intersections on the fourth line. -/
  onFourth : p34 ∈ lines 3 ∧ p24 ∈ lines 3 ∧ p14 ∈ lines 3

namespace MiquelFourLines

private theorem span_pair_eq_line {L : AffineSubspace ℝ Plane} {x y : Plane}
    (hd : Module.finrank ℝ L.direction = 1) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (Set.insert_subset_iff.2
    ⟨hx, Set.singleton_subset_iff.2 hy⟩)
  have hdim : Module.finrank ℝ (line[ℝ, x, y] : AffineSubspace ℝ Plane).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)
  have hdir := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    (hdim.trans hd.symm)
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle

private theorem not_collinear_of_split_lines {L T : AffineSubspace ℝ Plane} {x y z : Plane}
    (hdL : Module.finrank ℝ L.direction = 1) (hdT : Module.finrank ℝ T.direction = 1)
    (hLT : L ≠ T) (hxL : x ∈ L) (hyL : y ∈ L) (hxT : x ∈ T) (hzT : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) : ¬ Collinear ℝ ({x, y, z} : Set Plane) := by
  intro h
  have hzL : z ∈ L := span_pair_eq_line hdL hxL hyL hxy ▸
    h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  exact hLT ((span_pair_eq_line hdL hxL hzL hxz).symm.trans
    (span_pair_eq_line hdT hxT hzT hxz))

private theorem distinct_points (q : MiquelFourLines) (i j : Fin 6) (hne : i ≠ j) :
    ![q.p12, q.p13, q.p23, q.p34, q.p24, q.p14] i ≠
      ![q.p12, q.p13, q.p23, q.p34, q.p24, q.p14] j := fun h ↦ hne (q.pointDistinct h)

private theorem n123 (q : MiquelFourLines) :
    ¬ Collinear ℝ ({q.p12, q.p13, q.p23} : Set Plane) :=
  not_collinear_of_split_lines (q.lineDim 0) (q.lineDim 1)
    (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (q.lineDistinct h))
    q.onFirst.1 q.onFirst.2.1 q.onSecond.1 q.onSecond.2.1
    (q.distinct_points 0 1 (by decide)) (q.distinct_points 0 2 (by decide))

private theorem n124 (q : MiquelFourLines) :
    ¬ Collinear ℝ ({q.p12, q.p14, q.p24} : Set Plane) :=
  not_collinear_of_split_lines (q.lineDim 0) (q.lineDim 1)
    (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (q.lineDistinct h))
    q.onFirst.1 q.onFirst.2.2 q.onSecond.1 q.onSecond.2.2
    (q.distinct_points 0 5 (by decide)) (q.distinct_points 0 4 (by decide))

private theorem n134 (q : MiquelFourLines) :
    ¬ Collinear ℝ ({q.p13, q.p14, q.p34} : Set Plane) :=
  not_collinear_of_split_lines (q.lineDim 0) (q.lineDim 2)
    (fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (q.lineDistinct h))
    q.onFirst.2.1 q.onFirst.2.2 q.onThird.1 q.onThird.2.2
    (q.distinct_points 1 5 (by decide)) (q.distinct_points 1 3 (by decide))

private theorem n234 (q : MiquelFourLines) :
    ¬ Collinear ℝ ({q.p23, q.p24, q.p34} : Set Plane) :=
  not_collinear_of_split_lines (q.lineDim 1) (q.lineDim 2)
    (fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (q.lineDistinct h))
    q.onSecond.2.1 q.onSecond.2.2 q.onThird.2.1 q.onThird.2.2
    (q.distinct_points 2 4 (by decide)) (q.distinct_points 2 3 (by decide))

private def triangle (a b c : Plane) (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    Affine.Simplex ℝ Plane 2 :=
  ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr h⟩

private theorem vertices_mem_circumcircle {a b c : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    a ∈ (triangle a b c h).circumsphere ∧ b ∈ (triangle a b c h).circumsphere ∧
      c ∈ (triangle a b c h).circumsphere :=
  ⟨(triangle a b c h).mem_circumsphere 0, (triangle a b c h).mem_circumsphere 1,
    (triangle a b c h).mem_circumsphere 2⟩

/-- The circumcircle of the triangle cut out by the first three lines. -/
noncomputable def circle123 (q : MiquelFourLines) : Sphere Plane :=
  (triangle q.p12 q.p13 q.p23 q.n123).circumsphere

/-- The circumcircle of the triangle cut out by the first, second and fourth lines. -/
noncomputable def circle124 (q : MiquelFourLines) : Sphere Plane :=
  (triangle q.p12 q.p14 q.p24 q.n124).circumsphere

/-- The circumcircle of the triangle cut out by the first, third and fourth lines. -/
noncomputable def circle134 (q : MiquelFourLines) : Sphere Plane :=
  (triangle q.p13 q.p14 q.p34 q.n134).circumsphere

/-- The circumcircle of the triangle cut out by the second, third and fourth lines. -/
noncomputable def circle234 (q : MiquelFourLines) : Sphere Plane :=
  (triangle q.p23 q.p24 q.p34 q.n234).circumsphere

/-- The three pairwise intersections of the first three lines belong to their circumcircle. -/
theorem mem_circle123 (q : MiquelFourLines) :
    q.p12 ∈ q.circle123 ∧ q.p13 ∈ q.circle123 ∧ q.p23 ∈ q.circle123 :=
  vertices_mem_circumcircle q.n123

/-- The three pairwise intersections of lines 1, 2 and 4 belong to their circumcircle. -/
theorem mem_circle124 (q : MiquelFourLines) :
    q.p12 ∈ q.circle124 ∧ q.p14 ∈ q.circle124 ∧ q.p24 ∈ q.circle124 :=
  vertices_mem_circumcircle q.n124

/-- The three pairwise intersections of lines 1, 3 and 4 belong to their circumcircle. -/
theorem mem_circle134 (q : MiquelFourLines) :
    q.p13 ∈ q.circle134 ∧ q.p14 ∈ q.circle134 ∧ q.p34 ∈ q.circle134 :=
  vertices_mem_circumcircle q.n134

/-- The three pairwise intersections of lines 2, 3 and 4 belong to their circumcircle. -/
theorem mem_circle234 (q : MiquelFourLines) :
    q.p23 ∈ q.circle234 ∧ q.p24 ∈ q.circle234 ∧ q.p34 ∈ q.circle234 :=
  vertices_mem_circumcircle q.n234

private theorem not_mem_third_on_chord {S : Sphere Plane} {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ line[ℝ, a, b])
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : c ∉ S := by
  intro h
  have hb' := (S.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair ha
    (right_mem_affineSpan_pair ℝ a b)).2 hb
  have hc' := (S.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair ha hc).2 h
  exact hc'.elim hca fun hc'' ↦ hb'.elim hab.symm (fun hb'' ↦ hcb (hc''.trans hb''.symm))

/-- **Miquel point of four lines.** For four distinct planar affine lines with six distinct
pairwise intersections, the circumcircles of their four triangles have exactly one common
point. -/
theorem existsUnique_miquelPoint (q : MiquelFourLines) :
    ∃! p : Plane, p ∈ q.circle123 ∧ p ∈ q.circle124 ∧ p ∈ q.circle134 ∧ p ∈ q.circle234 := by
  let a := q.p12
  let b := q.p13
  let c := q.p23
  let d := q.p34
  let e := q.p24
  let f := q.p14
  have hab : a ≠ b := q.distinct_points 0 1 (by decide)
  have hac : a ≠ c := q.distinct_points 0 2 (by decide)
  have haf : a ≠ f := q.distinct_points 0 5 (by decide)
  have hae : a ≠ e := q.distinct_points 0 4 (by decide)
  have hbc : b ≠ c := q.distinct_points 1 2 (by decide)
  have hbd : b ≠ d := q.distinct_points 1 3 (by decide)
  have hcd : c ≠ d := q.distinct_points 2 3 (by decide)
  have hef : e ≠ f := q.distinct_points 4 5 (by decide)
  have hdf : d ≠ f := q.distinct_points 3 5 (by decide)
  have hde : d ≠ e := q.distinct_points 3 4 (by decide)
  have hbf : b ≠ f := q.distinct_points 1 5 (by decide)
  have hce : c ≠ e := q.distinct_points 2 4 (by decide)
  have linea : line[ℝ, a, b] = q.lines 0 :=
    span_pair_eq_line (q.lineDim 0) q.onFirst.1 q.onFirst.2.1 hab
  have lineb : line[ℝ, c, a] = q.lines 1 :=
    span_pair_eq_line (q.lineDim 1) q.onSecond.2.1 q.onSecond.1 hac.symm
  have linec : line[ℝ, b, c] = q.lines 2 :=
    span_pair_eq_line (q.lineDim 2) q.onThird.1 q.onThird.2.1 hbc
  have lined : line[ℝ, f, e] = q.lines 3 :=
    span_pair_eq_line (q.lineDim 3) q.onFourth.2.2 q.onFourth.2.1 hef.symm
  have linea' : line[ℝ, a, f] = q.lines 0 :=
    span_pair_eq_line (q.lineDim 0) q.onFirst.1 q.onFirst.2.2 haf
  have lineb' : line[ℝ, e, a] = q.lines 1 :=
    span_pair_eq_line (q.lineDim 1) q.onSecond.2.2 q.onSecond.1 hae.symm
  obtain ⟨ha123, hb123, hc123⟩ := q.mem_circle123
  obtain ⟨ha124, hf124, he124⟩ := q.mem_circle124
  obtain ⟨hb134, hf134, hd134⟩ := q.mem_circle134
  obtain ⟨hc234, he234, hd234⟩ := q.mem_circle234
  obtain ⟨m, hm124, hm134, hm234⟩ := MetaMathlibExt.miquel_theorem a b c d e f q.n123
    (linec.symm ▸ q.onThird.2.2) (lineb.symm ▸ q.onSecond.2.2) (linea.symm ▸ q.onFirst.2.2)
    hbd.symm hcd.symm hce.symm hae.symm haf.symm hbf.symm
    q.circle124.center q.circle134.center q.circle234.center
    q.circle124.radius q.circle134.radius q.circle234.radius
    ⟨ha124, he124, hf124⟩ ⟨hb134, hf134, hd134⟩ ⟨hc234, hd234, he234⟩
  obtain ⟨m', hm'123, hm'134, hm'234⟩ := MetaMathlibExt.miquel_theorem a f e d c b q.n124
    (lined.symm ▸ q.onFourth.1) (lineb'.symm ▸ q.onSecond.2.1) (linea'.symm ▸ q.onFirst.2.1)
    hdf hde hce hac.symm hab.symm hbf
    q.circle123.center q.circle134.center q.circle234.center
    q.circle123.radius q.circle134.radius q.circle234.radius
    ⟨ha123, hc123, hb123⟩ ⟨hf134, hb134, hd134⟩ ⟨he234, hd234, hc234⟩
  have hd124 : d ∉ q.circle124 :=
    not_mem_third_on_chord hf124 he124 (lined.symm ▸ q.onFourth.1) hef.symm hdf hde
  have hd123 : d ∉ q.circle123 :=
    not_mem_third_on_chord hb123 hc123 (linec.symm ▸ q.onThird.2.2) hbc hbd.symm hcd.symm
  have hs : q.circle134 ≠ q.circle234 := by
    intro h
    have l : line[ℝ, b, d] = q.lines 2 :=
      span_pair_eq_line (q.lineDim 2) q.onThird.1 q.onThird.2.2 hbd
    exact not_mem_third_on_chord hb134 hd134 (l.symm ▸ q.onThird.2.1) hbd
      hbc.symm hcd (h.symm ▸ hc234)
  have hmd : d ≠ m := fun h ↦ hd124 (h.symm ▸ hm124)
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  have uniqueSecond {z : Plane} (hz134 : z ∈ q.circle134) (hz234 : z ∈ q.circle234) :
      z = d ∨ z = m :=
    eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hdim hs hmd
      hd134 hm134 hz134 hd234 hm234 hz234
  have heq : m' = m := (uniqueSecond hm'134 hm'234).resolve_left (fun h ↦ hd123 (h ▸ hm'123))
  refine ⟨m, ⟨heq ▸ hm'123, hm124, hm134, hm234⟩, ?_⟩
  rintro z ⟨hz123, _, hz134, hz234⟩
  exact (uniqueSecond hz134 hz234).resolve_left (fun h ↦ hd123 (h ▸ hz123))

end MiquelFourLines

end EuclideanGeometry
