/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import MathlibExt.Geometry.Euclidean.StraightedgeAndCompassMarking

import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Logic.Relation
import MathlibExt.Geometry.Euclidean.CompassConstruction

/-!
# Straightedge-and-compass point constructions

Start from a finite set of at least two marked points in the Euclidean plane and no drawn curves.
Draw a full line through two different marked points, draw the circle centered at a marked point
through another marked point, or mark a chosen point in the finite intersection of two already
drawn curves. A marked point itself witnesses nonemptiness, so singleton intersections are allowed.
Only finite histories count; there is no arbitrary-point or limiting operation.

## References

* Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html),
  remixed by Oscar Levin, Annual Remixed Edition 2020, §8.1.3, “Constructible Numbers,” for the
  line and intersection operations (the book allows transfer of a marked length).
* Euclid, [*Elements*, Book I, Proposition 2](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI2.html),
  D. E. Joyce's edition and guide, for the collapsing-compass convention. We use the same
  circle as `EuclideanGeometry.CompassConstruction.through`.
* Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1),
  arXiv v1, May 31, 2018, §2 (finite derivations) and §4 (Manin's version of the drawing rules).
-/

public section

open Set

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private structure Configuration where
  points : Set Plane
  curves : Set (Set Plane)

-- All curves are stored by their exact point sets; drawing never changes the marked points.
private inductive Draw (S : Set Plane) : Set Plane → Prop
  | line {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : Draw S ↑line[ℝ, a, b]
  | circle {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
      Draw S (EuclideanGeometry.CompassConstruction.through a b : Set Plane)

private inductive Step : Configuration → Configuration → Prop
  | draw {C : Configuration} {L : Set Plane} (h : Draw C.points L) :
      Step C { C with curves := insert L C.curves }
  | mark {C : Configuration} {p : Plane} (hp : Markable C.curves p) :
      Step C { C with points := insert p C.points }

private abbrev Reachable (S : Set Plane) (C : Configuration) : Prop :=
  Relation.ReflTransGen Step ⟨S, ∅⟩ C

/-- **Straightedge-and-compass point constructions.** For a finite seed `S` of at least two
points in the real Euclidean plane, the points that can be marked after a finite sequence of
legal moves, including zero moves. Initially only `S` is marked and no curves are drawn. A move
can draw the complete line through two distinct marked points, draw a circle centered at one
marked point through a different marked point, or mark any one point in the nonempty finite
intersection of two drawn curves. A tangency is allowed, and either point of a two-point
intersection is allowed. Coincident curves do not permit a mark, as their intersection is
infinite. No transfer of a compass opening, arbitrary point, or limit is a primitive move.

Sources: Thomas W. Judson (remixed by Oscar Levin), *Abstract Algebra: Theory and Applications,
Remixed!*, §8.1.3; Euclid, *Elements*, Book I, Proposition 2 (D. E. Joyce's guide);
Vladimir Uspenskiy and Alexander Shen, *Algorithms and Geometric Constructions*, §§2 and 4. -/
def constructiblePoints (S : Finset (EuclideanSpace ℝ (Fin 2))) (_hS : 2 ≤ S.card) :
    Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ C, Reachable (↑S) C ∧ p ∈ C.points}

private theorem Draw.mono {S T : Set Plane} {L : Set Plane} (h : Draw S L) (hst : S ⊆ T) :
    Draw T L := by
  cases h with
  | line ha hb hne => exact .line (hst ha) (hst hb) hne
  | circle ha hb hne => exact .circle (hst ha) (hst hb) hne

private theorem Reachable.seed_subset {S : Set Plane} {C : Configuration} (h : Reachable S C) :
    S ⊆ C.points := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hstep ih =>
    cases hstep with
    | draw => exact ih
    | mark => exact ih.trans (subset_insert _ _)

private def appendConfiguration (C D : Configuration) : Configuration :=
  ⟨D.points ∪ C.points, D.curves ∪ C.curves⟩

-- A second history can be replayed with the first history's marks and curves already available.
private theorem Reachable.append {S : Set Plane} {C D : Configuration}
    (hC : Reachable S C) (hD : Reachable S D) : Reachable S (appendConfiguration C D) := by
  have hLift (E F : Configuration) (h : Step E F) :
      Step (appendConfiguration C E) (appendConfiguration C F) := by
    cases h with
    | draw h =>
      simpa only [appendConfiguration, insert_union] using
        (Step.draw (C := appendConfiguration C _) (h.mono subset_union_left))
    | mark h =>
      obtain ⟨L, hL, K, hK, hf, hp⟩ := h
      simpa only [appendConfiguration, insert_union] using
        (Step.mark (C := appendConfiguration C _) ⟨L, Or.inl hL, K, Or.inl hK, hf, hp⟩)
  have hstart : appendConfiguration C ⟨S, ∅⟩ = C := by
    cases C
    simp only [appendConfiguration, empty_union, union_eq_right.mpr hC.seed_subset]
  have h := Relation.ReflTransGen.lift (appendConfiguration C) hLift _ _ hD
  change Relation.ReflTransGen Step (appendConfiguration C ⟨S, ∅⟩) (appendConfiguration C D) at h
  rw [hstart] at h
  exact hC.trans h

private theorem reachable_of_finset {S : Finset Plane} {hS : 2 ≤ S.card} (T : Finset Plane)
    (hT : (↑T : Set Plane) ⊆ constructiblePoints S hS) :
    ∃ C, Reachable (↑S) C ∧ (↑T : Set Plane) ⊆ C.points := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⟨↑S, ∅⟩, .refl, by simp⟩
  | insert p T _ ih =>
    obtain ⟨C, hC, hTC⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert p T)).trans hT)
    have hp : p ∈ constructiblePoints S hS := hT (by simp)
    obtain ⟨D, hD, hpD⟩ := hp
    refine ⟨appendConfiguration C D, hC.append hD, ?_⟩
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨Or.inl hpD, hTC.trans subset_union_right⟩

private theorem draw_inter {S : Finset Plane} {hS : 2 ≤ S.card} {L K : Set Plane} {p : Plane}
    (hL : Draw (constructiblePoints S hS) L) (hK : Draw (constructiblePoints S hS) K)
    (hf : (L ∩ K).Finite) (hp : p ∈ L ∩ K) : p ∈ constructiblePoints S hS := by
  classical
  have hOnFinite {U : Set Plane} {X : Set Plane} (h : Draw U X) :
      ∃ T : Finset Plane, (↑T : Set Plane) ⊆ U ∧ Draw (↑T : Set Plane) X := by
    cases h with
    | @line a b ha hb hne =>
      exact ⟨{a, b}, by simp [insert_subset_iff, ha, hb], .line (by simp) (by simp) hne⟩
    | @circle a b ha hb hne =>
      exact ⟨{a, b}, by simp [insert_subset_iff, ha, hb], .circle (by simp) (by simp) hne⟩
  obtain ⟨T, hT, hLT⟩ := hOnFinite hL
  obtain ⟨U, hU, hKU⟩ := hOnFinite hK
  have hTU : (↑(T ∪ U) : Set Plane) ⊆ constructiblePoints S hS := by
    rw [Finset.coe_union]
    exact union_subset hT hU
  obtain ⟨C, hC, hpts⟩ := reachable_of_finset (T ∪ U) hTU
  have hLC := hLT.mono ((Finset.coe_subset.mpr Finset.subset_union_left).trans hpts)
  have hKC := hKU.mono ((Finset.coe_subset.mpr Finset.subset_union_right).trans hpts)
  have hmark : Step { C with curves := insert K (insert L C.curves) }
      ⟨insert p C.points, insert K (insert L C.curves)⟩ :=
    .mark ⟨L, mem_insert_of_mem _ (mem_insert _ _), K, mem_insert _ _, hf, hp⟩
  exact ⟨_, ((hC.tail (.draw hLC)).tail (.draw hKC)).tail hmark, mem_insert _ _⟩

/-- **Seed points.** Every point of a finite seed of at least two points is constructible from it
without making any moves. -/
theorem mem_constructiblePoints_of_mem {S : Finset (EuclideanSpace ℝ (Fin 2))} {hS : 2 ≤ S.card}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) : p ∈ constructiblePoints S hS :=
  ⟨⟨↑S, ∅⟩, .refl, hp⟩

variable {S : Finset (EuclideanSpace ℝ (Fin 2))} {hS : 2 ≤ S.card}
  {a b c d p : EuclideanSpace ℝ (Fin 2)}

/-- **Intersect two lines.** Given constructible points `a ≠ b` and `c ≠ d` from a finite seed
of at least two points, a point in the finite intersection of the line through `a` and `b` with
the line through `c` and `d` is constructible. -/
theorem mem_constructiblePoints_of_line_inter_line
    (ha : a ∈ constructiblePoints S hS) (hb : b ∈ constructiblePoints S hS)
    (hc : c ∈ constructiblePoints S hS) (hd : d ∈ constructiblePoints S hS) (hab : a ≠ b)
    (hcd : c ≠ d)
    (hf : ((line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (line[ℝ, c, d] : Set _)).Finite)
    (hp : p ∈ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (line[ℝ, c, d] : Set _)) :
    p ∈ constructiblePoints S hS :=
  draw_inter (.line ha hb hab) (.line hc hd hcd) hf hp

-- Three distinct points on the sphere would be affinely independent, but a line is collinear.
private theorem finite_line_inter_sphere (a b c : Plane) (r : ℝ) :
    ((line[ℝ, a, b] : Set Plane) ∩ Metric.sphere c r).Finite := by
  let I := (line[ℝ, a, b] : Set Plane) ∩ Metric.sphere c r
  by_cases h : ∃ x ∈ I, ∃ y ∈ I, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine ((finite_singleton y).insert x).subset ?_
    intro z hz
    by_contra hn
    have hxz : x ≠ z := fun e ↦ hn (e ▸ mem_insert x {y})
    have hyz : y ≠ z := fun e ↦ hn (e ▸ mem_insert_of_mem x (mem_singleton y))
    have hs : EuclideanGeometry.Cospherical (Metric.sphere c r) :=
      (⟨c, r⟩ : EuclideanGeometry.Sphere Plane).cospherical
    have hind := hs.affineIndependent_of_mem_of_ne hx.2 hy.2 hz.2 hxy hxz hyz
    exact (affineIndependent_iff_not_collinear_set.mp hind)
      (collinear_triple_of_mem_affineSpan_pair hx.1 hy.1 hz.1)
  · exact Set.Subsingleton.finite fun x hx y hy ↦ by
      by_contra hxy
      exact h ⟨x, hx, y, hy, hxy⟩

/-- **Intersect a line and a circle.** For constructible points `a ≠ b` and `c ≠ d` from a finite
seed of at least two points, any point in the intersection of the full line through `a` and `b`
with the circle centered at `c` through `d` is constructible. The intersection is automatically
finite, and this includes tangency. -/
theorem mem_constructiblePoints_of_line_inter_circle
    (ha : a ∈ constructiblePoints S hS) (hb : b ∈ constructiblePoints S hS)
    (hc : c ∈ constructiblePoints S hS) (hd : d ∈ constructiblePoints S hS) (hab : a ≠ b)
    (hcd : c ≠ d) (hp : p ∈ (line[ℝ, a, b] : Set _) ∩ Metric.sphere c (dist c d)) :
    p ∈ constructiblePoints S hS :=
  draw_inter (.line ha hb hab) (.circle hc hd hcd) (finite_line_inter_sphere a b c _) hp

/-- **Intersect two circles.** For constructible `a ≠ b` and `c ≠ d` from a finite seed of at least
two points, a point in the finite intersection of the circles centered at `a` through `b` and at
`c` through `d` is constructible. In particular either point of a two-point intersection may be
chosen. -/
theorem mem_constructiblePoints_of_circle_inter_circle
    (ha : a ∈ constructiblePoints S hS) (hb : b ∈ constructiblePoints S hS)
    (hc : c ∈ constructiblePoints S hS) (hd : d ∈ constructiblePoints S hS) (hab : a ≠ b)
    (hcd : c ≠ d) (hf : (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite)
    (hp : p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)) :
    p ∈ constructiblePoints S hS :=
  draw_inter (.circle ha hb hab) (.circle hc hd hcd) hf hp

/-- **Induction on straightedge-and-compass constructions.** Let `S` be a finite seed of at
least two points in the real Euclidean plane. A set `T` containing `S` contains all points
constructible from `S` provided it contains every point of a finite line–line or circle–circle
intersection, and every point of a line–circle intersection, when the curves are determined by
points of `T`. Each full line is determined by two distinct points, and each circle by a center
and a different point on it. Line–circle intersections are always finite. -/
theorem constructiblePoints_subset {T : Set (EuclideanSpace ℝ (Fin 2))} (hST : (↑S : Set _) ⊆ T)
    (hll : ∀ ⦃a b c d p : EuclideanSpace ℝ (Fin 2)⦄, a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
      c ≠ d → ((line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (line[ℝ, c, d] : Set _)).Finite →
      p ∈ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (line[ℝ, c, d] : Set _) → p ∈ T)
    (hlc : ∀ ⦃a b c d p : EuclideanSpace ℝ (Fin 2)⦄, a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
      c ≠ d → p ∈ (line[ℝ, a, b] : Set _) ∩ Metric.sphere c (dist c d) → p ∈ T)
    (hcc : ∀ ⦃a b c d p : EuclideanSpace ℝ (Fin 2)⦄, a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
      c ≠ d → (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite →
      p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d) → p ∈ T) :
    constructiblePoints S hS ⊆ T := by
  have hinv {C : Configuration} (hC : Reachable (↑S) C) :
      C.points ⊆ T ∧ ∀ L ∈ C.curves, Draw T L := by
    induction hC with
    | refl => exact ⟨hST, by simp⟩
    | tail _ hstep ih =>
      obtain ⟨hpoints, hcurves⟩ := ih
      cases hstep with
      | draw h =>
        refine ⟨hpoints, ?_⟩
        intro K hK
        rcases mem_insert_iff.mp hK with rfl | hK
        · exact h.mono hpoints
        · exact hcurves K hK
      | mark h =>
        refine ⟨insert_subset_iff.mpr ⟨?_, hpoints⟩, hcurves⟩
        obtain ⟨L, hL, K, hK, hfin, hp⟩ := h
        rcases hcurves L hL with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;>
          rcases hcurves K hK with ⟨hc, hd, hcd⟩ | ⟨hc, hd, hcd⟩
        · exact hll ha hb hc hd hab hcd hfin hp
        · exact hlc ha hb hc hd hab hcd hp
        · rw [inter_comm] at hp
          exact hlc hc hd ha hb hcd hab hp
        · exact hcc ha hb hc hd hab hcd hfin hp
  rintro p ⟨C, hC, hp⟩
  exact (hinv hC).1 hp

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
