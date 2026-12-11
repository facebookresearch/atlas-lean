/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SzemerediTrotter.Drawing
public import MathlibExt.Geometry.SzemerediTrotter.IncidenceCounting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The straight-line drawing of the incidence graph in the plane

For a finite set `P` of points of the Euclidean plane and a finite set `L` of lines, the vertices of
`IncidenceAlgebra.planeIncidenceGraph P L` are the points, ordered lexicographically by their
coordinates, joined along each line by consecutive points. It is drawn with straight segments
(`planeIncidenceDrawing`). Distinct lines meet in at most one point, so a crossing is determined by
the ordered pair of lines that carry its two edges. This gives
`planeIncidenceDrawing_numCrossings_le`: the drawing has at most `|L| ^ 2` crossings.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

namespace IncidenceAlgebra

open Function Set

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the space of the points and lines. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinates `(p 0, p 1)` of a point of the plane, as an element of `ℝ × ℝ`, the space in
which the drawings of `Drawing.lean` live. -/
def planeCoordinates (p : Plane) : ℝ × ℝ := (p 0, p 1)

/-- Distinct points of the plane have distinct coordinates. -/
theorem planeCoordinates_injective : Injective planeCoordinates := by
  intro p q h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- `planeCoordinates` is continuous. -/
theorem planeCoordinates_continuous : Continuous planeCoordinates :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous.prodMk
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous

/-- The lexicographic key of a point of the plane: its first coordinate, then its second. -/
def planeKey (p : Plane) : ℝ ×ₗ ℝ := toLex (planeCoordinates p)

/-- The linear order on a finite set `P` of points of the plane given by `planeKey`: `p < q` when
`p 0 < q 0`, or `p 0 = q 0` and `p 1 < q 1`. -/
noncomputable abbrev planeOrder (P : Finset Plane) : LinearOrder ↥P :=
  LinearOrder.lift' (fun p => planeKey p)
    (toLex.injective.comp (planeCoordinates_injective.comp Subtype.coe_injective))

/-- The strict order of `planeOrder P`. -/
noncomputable abbrev planeLT (P : Finset Plane) : LT ↥P := (planeOrder P).toLT
/-- The non-strict order of `planeOrder P`. -/
noncomputable abbrev planeLE (P : Finset Plane) : LE ↥P := (planeOrder P).toLE
/-- The partial order underlying `planeOrder P`. -/
noncomputable abbrev planePartialOrder (P : Finset Plane) : PartialOrder ↥P :=
  (planeOrder P).toPartialOrder
/-- The preorder underlying `planeOrder P`. -/
noncomputable abbrev planePreorder (P : Finset Plane) : Preorder ↥P :=
  (planeOrder P).toPartialOrder.toPreorder

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

private theorem lt_iff_coordinates {p q : Plane} :
    planeKey p < planeKey q ↔ p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1 :=
  Prod.Lex.toLex_lt_toLex

private theorem between_of_segment {p q w : Plane}
    (hpq : planeKey p < planeKey q) (hwp : w ≠ p) (hwq : w ≠ q)
    (hw : w ∈ segment ℝ p q) :
    planeKey p < planeKey w ∧ planeKey w < planeKey q := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hw
  have ha' : 0 < a := by
    apply lt_of_le_of_ne ha
    intro ha0
    apply hwq
    have hb1 : b = 1 := by linarith
    simpa [← ha0, hb1] using h.symm
  have hb' : 0 < b := by
    apply lt_of_le_of_ne hb
    intro hb0
    apply hwp
    have ha1 : a = 1 := by linarith
    simpa [ha1, ← hb0] using h.symm
  have hcoord (i : Fin 2) : a * p i + b * q i = w i := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun x : Plane => x i) h
  have hbetween (i : Fin 2) (hi : p i < q i) : p i < w i ∧ w i < q i := by
    have hl := mul_pos hb' (sub_pos.mpr hi)
    have hr := mul_pos ha' (sub_pos.mpr hi)
    have hp := congrArg (fun t : ℝ => t * p i) hab
    have hq := congrArg (fun t : ℝ => t * q i) hab
    constructor <;> nlinarith [hcoord i]
  rcases lt_iff_coordinates.mp hpq with h0 | ⟨h0, h1⟩
  · exact ⟨lt_iff_coordinates.mpr (.inl (hbetween 0 h0).1),
      lt_iff_coordinates.mpr (.inl (hbetween 0 h0).2)⟩
  · have hw0 : w 0 = p 0 := by
      rw [← hcoord 0, ← h0, ← add_mul, hab, one_mul]
    exact ⟨lt_iff_coordinates.mpr (.inr ⟨hw0.symm, (hbetween 1 h1).1⟩),
      lt_iff_coordinates.mpr (.inr ⟨hw0.trans h0, (hbetween 1 h1).2⟩)⟩

open Classical in
/-- The incidence graph of the points `P` and the lines `L`: two points of `P` are adjacent when
they are consecutive, in `planeOrder`, among the points of `P` on some line of `L`
(`incidenceGraph`). -/
noncomputable def planeIncidenceGraph (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :
    SimpleGraph ↥P :=
  incidenceGraph Finset.univ L (fun (p : ↥P) ℓ => (p : Plane) ∈ ℓ)

private theorem segment_subset_line {ℓ : AffineSubspace ℝ Plane} {u v : Plane}
    (hu : u ∈ ℓ) (hv : v ∈ ℓ) : segment ℝ u v ⊆ ℓ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, _, rfl⟩
  exact AffineMap.lineMap_mem t hu hv

open Classical in
/-- If `p` and `q` are adjacent in `planeIncidenceGraph P L`, the segment from `p` to `q` contains
no point `w` of `P` other than `p` and `q`: such a `w` would lie on their common line strictly
between them, so `p` and `q` would not be consecutive on it. -/
theorem planeIncidenceGraph_no_vertex_on_segment
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q w : ↥P}
    (hadj : (planeIncidenceGraph P L).Adj p q) (hwp : w ≠ p) (hwq : w ≠ q) :
    (w : Plane) ∉ segment ℝ (p : Plane) (q : Plane) := by
  have ordered {u v : ↥P} (huv : u < v) (he : (planeIncidenceGraph P L).Adj u v)
      (hwu : w ≠ u) (hwv : w ≠ v) : (w : Plane) ∉ segment ℝ (u : Plane) (v : Plane) := by
    intro hw
    let onLine (x : ↥P) (ℓ : AffineSubspace ℝ Plane) := (x : Plane) ∈ ℓ
    obtain ⟨ℓ, _, hpairs⟩ := incidenceGraph_adj_ordered Finset.univ L onLine huv he
    have huv' := List.of_mem_zip hpairs
    have hu : (u : Plane) ∈ ℓ := by simpa [pointsOn, onLine] using huv'.1
    have hv : (v : Plane) ∈ ℓ := by simpa [pointsOn, onLine] using List.mem_of_mem_drop huv'.2
    have hwℓ := segment_subset_line hu hv hw
    have hlisted : w ∈ pointsOn Finset.univ onLine ℓ := by simpa [pointsOn, onLine] using hwℓ
    exact consecutivePairs_no_between lt_asymm (Finset.sortedLT_sort _).pairwise hpairs hlisted
      (between_of_segment huv (fun h => hwu (Subtype.ext h)) (fun h => hwv (Subtype.ext h)) hw)
  rcases lt_or_gt_of_ne hadj.ne with hpq | hqp
  · exact ordered hpq hadj hwp hwq
  · rw [segment_symm]
    exact ordered hqp hadj.symm hwq hwp

/-- The straight segment from `u` to `v`, as a path in `ℝ × ℝ` between their coordinates: the
image of `Path.segment u v` under `planeCoordinates`. -/
noncomputable def planeEdgePath (u v : Plane) : Path (planeCoordinates u) (planeCoordinates v) :=
  (Path.segment u v).map planeCoordinates_continuous

/-- For `u ≠ v` the path `planeEdgePath u v` is injective. -/
theorem planeEdgePath_injective {u v : Plane} (hne : u ≠ v) :
    Injective (planeEdgePath u v) :=
  planeCoordinates_injective.comp (Path.segment_injective_of_ne hne)

/-- The range of `planeEdgePath u v` is the image under `planeCoordinates` of the segment from `u`
to `v`. -/
theorem planeEdgePath_range (u v : Plane) :
    range (planeEdgePath u v) = planeCoordinates '' segment ℝ u v := by
  rw [← Path.range_segment]
  exact range_comp planeCoordinates (Path.segment u v)

/-- The two orientations of an edge are drawn on the same set. -/
theorem planeEdgePath_range_symm (u v : Plane) :
    range (planeEdgePath u v) = range (planeEdgePath v u) := by
  rw [planeEdgePath_range, planeEdgePath_range, segment_symm]

/-- If `p` and `q` are adjacent in the incidence graph, no other vertex `w` lies on the path of the
edge `p q`, in the coordinates of the drawing. -/
theorem planeIncidenceGraph_no_vertex_on_path
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q w : ↥P}
    (hadj : (planeIncidenceGraph P L).Adj p q) (hwp : w ≠ p) (hwq : w ≠ q) :
    planeCoordinates (w : Plane) ∉ range (planeEdgePath (p : Plane) (q : Plane)) := by
  rw [planeEdgePath_range]
  rintro ⟨x, hx, he⟩
  exact planeIncidenceGraph_no_vertex_on_segment hadj hwp hwq
    (planeCoordinates_injective he ▸ hx)

private theorem consecutive_same_list_eq {P : Finset Plane} {p q r s : ↥P}
    {points : List ↥P} {x : Plane} (hsorted : points.Pairwise (· < ·))
    (hpq : (p, q) ∈ points.zip (points.drop 1))
    (hrs : (r, s) ∈ points.zip (points.drop 1))
    (hpx : planeKey (p : Plane) < planeKey x) (hxq : planeKey x < planeKey (q : Plane))
    (hrx : planeKey (r : Plane) < planeKey x) (hxs : planeKey x < planeKey (s : Plane)) :
    (p, q) = (r, s) := by
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  obtain ⟨hr, hs⟩ := List.of_mem_zip hrs
  have hrq : planeKey (r : Plane) < planeKey (q : Plane) := lt_trans hrx hxq
  have hps : planeKey (p : Plane) < planeKey (s : Plane) := lt_trans hpx hxs
  have hpq' : planeKey (p : Plane) < planeKey (q : Plane) := lt_trans hpx hxq
  rcases lt_trichotomy p r with hpr | rfl | hrp
  · exact (consecutivePairs_no_between lt_asymm hsorted hpq hr ⟨hpr, hrq⟩).elim
  · rcases lt_trichotomy q s with hqs | rfl | hsq
    · exact (consecutivePairs_no_between lt_asymm hsorted hrs (List.mem_of_mem_drop hq)
        ⟨hpq', hqs⟩).elim
    · rfl
    · exact (consecutivePairs_no_between lt_asymm hsorted hpq (List.mem_of_mem_drop hs)
        ⟨hps, hsq⟩).elim
  · exact (consecutivePairs_no_between lt_asymm hsorted hrs hp ⟨hrp, hps⟩).elim

open Classical in
/-- Two different edges `p q` and `r s` of `planeIncidenceGraph P L` (with `p < q`, `r < s` and
`(p, q) ≠ (r, s)`), drawn as straight segments, have at most one point in common that is not a
vertex. The hypothesis `hline` says that every line of `L` is the affine span of two points. -/
theorem planeIncidenceGraph_crossings_subsingleton
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q r s : ↥P}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (hpq : p < q) (hrs : r < s) (hne : (p, q) ≠ (r, s))
    (h₁ : (planeIncidenceGraph P L).Adj p q) (h₂ : (planeIncidenceGraph P L).Adj r s) :
    ((range (planeEdgePath (p : Plane) (q : Plane)) ∩
      range (planeEdgePath (r : Plane) (s : Plane))) \
      range (fun w : ↥P => planeCoordinates (w : Plane))).Subsingleton := by
  let onLine (u : ↥P) (ℓ : AffineSubspace ℝ Plane) := (u : Plane) ∈ ℓ
  obtain ⟨ℓ, hℓ, hpair₁⟩ := incidenceGraph_adj_ordered Finset.univ L onLine hpq h₁
  obtain ⟨m, hm, hpair₂⟩ := incidenceGraph_adj_ordered Finset.univ L onLine hrs h₂
  rw [planeEdgePath_range, planeEdgePath_range, ← image_inter planeCoordinates_injective]
  rintro _ ⟨⟨x, ⟨hxpq, hxrs⟩, rfl⟩, hxv⟩ _ ⟨⟨y, ⟨hypq, hyrs⟩, rfl⟩, _⟩
  have hxne (w : ↥P) : x ≠ (w : Plane) := by
    intro he
    exact hxv ⟨w, congrArg planeCoordinates he.symm⟩
  by_cases hℓm : ℓ = m
  · subst m
    have hb₁ := between_of_segment hpq (hxne p) (hxne q) hxpq
    have hb₂ := between_of_segment hrs (hxne r) (hxne s) hxrs
    exact (hne (consecutive_same_list_eq (Finset.sortedLT_sort _).pairwise hpair₁ hpair₂
      hb₁.1 hb₁.2 hb₂.1 hb₂.2)).elim
  · obtain ⟨hp, hq⟩ := List.of_mem_zip hpair₁
    obtain ⟨hr, hs⟩ := List.of_mem_zip hpair₂
    have hsub₁ : segment ℝ (p : Plane) (q : Plane) ⊆ ℓ :=
      segment_subset_line (by simpa [pointsOn, onLine] using hp)
        (by simpa [pointsOn, onLine] using List.mem_of_mem_drop hq)
    have hsub₂ : segment ℝ (r : Plane) (s : Plane) ⊆ m :=
      segment_subset_line (by simpa [pointsOn, onLine] using hr)
        (by simpa [pointsOn, onLine] using List.mem_of_mem_drop hs)
    congr 1
    by_contra hxy
    exact hℓm (line_eq_of_two_points (hline ℓ hℓ) (hline m hm)
      (hsub₁ hxpq) (hsub₁ hypq) (hsub₂ hxrs) (hsub₂ hyrs) hxy)

/-- The paths drawn for two edges `p q` and `r s` of `planeIncidenceGraph P L` with different
endpoint sets (`{p, q} ≠ {r, s}`) have a finite intersection, counting any shared endpoint. The
hypothesis `hline` says that every line of `L` is the affine span of two points. -/
theorem planeIncidenceGraph_finite_intersection
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q r s : ↥P}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (h₁ : (planeIncidenceGraph P L).Adj p q) (h₂ : (planeIncidenceGraph P L).Adj r s)
    (hne : ({p, q} : Set ↥P) ≠ {r, s}) :
    (range (planeEdgePath (p : Plane) (q : Plane)) ∩
      range (planeEdgePath (r : Plane) (s : Plane))).Finite := by
  wlog hpq : p < q generalizing p q with orderedLeft
  · rw [planeEdgePath_range_symm (p : Plane) (q : Plane)]
    exact orderedLeft h₁.symm (by simpa only [Set.pair_comm q p] using hne)
      (lt_of_le_of_ne (le_of_not_gt hpq) h₁.ne.symm)
  wlog hrs : r < s generalizing r s with orderedRight
  · rw [planeEdgePath_range_symm (r : Plane) (s : Plane)]
    exact orderedRight h₂.symm (by simpa only [Set.pair_comm s r] using hne)
      (lt_of_le_of_ne (le_of_not_gt hrs) h₂.ne.symm)
  have hpairs : (p, q) ≠ (r, s) := by
    intro he
    cases he
    exact hne rfl
  exact (planeIncidenceGraph_crossings_subsingleton hline hpq hrs hpairs h₁ h₂).finite.of_sdiff
    (finite_range (fun w : ↥P => planeCoordinates (w : Plane)))

open Classical in
/-- `planeConsecutiveOn ℓ p q` says that `p` and `q` are consecutive, in this order, in the
increasing list (for `planeOrder`) of the points of `P` that lie on the line `ℓ`. -/
def planeConsecutiveOn {P : Finset Plane} (ℓ : AffineSubspace ℝ Plane) (p q : ↥P) : Prop :=
  let points :=
    pointsOn Finset.univ (fun (u : ↥P) (m : AffineSubspace ℝ Plane) => (u : Plane) ∈ m) ℓ
  (p, q) ∈ points.zip (points.drop 1)

open Classical in
/-- If `p < q` are adjacent in the incidence graph, some line `ℓ ∈ L` has `p` and `q` consecutive on
it. -/
theorem planeIncidenceGraph_support {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    {p q : ↥P} (hpq : p < q) (hadj : (planeIncidenceGraph P L).Adj p q) :
    ∃ ℓ ∈ L, planeConsecutiveOn ℓ p q :=
  incidenceGraph_adj_ordered Finset.univ L (fun (u : ↥P) m => (u : Plane) ∈ m) hpq hadj

/-- If `p` and `q` are consecutive on `ℓ`, the path of the edge `p q` lies in the image of `ℓ` under
`planeCoordinates`. -/
theorem planeConsecutiveOn_path_subset {P : Finset Plane} {ℓ : AffineSubspace ℝ Plane}
    {p q : ↥P} (hpq : planeConsecutiveOn ℓ p q) :
    range (planeEdgePath (p : Plane) (q : Plane)) ⊆ planeCoordinates '' (ℓ : Set Plane) := by
  classical
  unfold planeConsecutiveOn at hpq
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  rw [planeEdgePath_range]
  apply image_mono
  exact segment_subset_line (by simpa [pointsOn] using hp)
    (by simpa [pointsOn] using List.mem_of_mem_drop hq)

/-- If `(p, q)` and `(r, s)` are both consecutive pairs on the same line `ℓ` and the paths of the
edges `p q` and `r s` share a point that is not a vertex, then `(p, q) = (r, s)`. -/
theorem planeConsecutiveOn_eq_of_intersection {P : Finset Plane} {ℓ : AffineSubspace ℝ Plane}
    {p q r s : ↥P} (hpq : planeConsecutiveOn ℓ p q) (hrs : planeConsecutiveOn ℓ r s)
    {x : ℝ × ℝ} (hx₁ : x ∈ range (planeEdgePath (p : Plane) (q : Plane)))
    (hx₂ : x ∈ range (planeEdgePath (r : Plane) (s : Plane)))
    (hxv : x ∉ range (fun w : ↥P => planeCoordinates (w : Plane))) :
    (p, q) = (r, s) := by
  classical
  rw [planeEdgePath_range] at hx₁ hx₂
  obtain ⟨y, hy, rfl⟩ := hx₁
  obtain ⟨z, hz, he⟩ := hx₂
  have hz' : y ∈ segment ℝ (r : Plane) (s : Plane) := planeCoordinates_injective he ▸ hz
  have hne (w : ↥P) : y ≠ (w : Plane) := by
    intro he
    exact hxv ⟨w, congrArg planeCoordinates he.symm⟩
  unfold planeConsecutiveOn at hpq hrs
  have hsorted := (Finset.sortedLT_sort
    ((Finset.univ : Finset ↥P).filter fun (w : ↥P) => (w : Plane) ∈ ℓ)).pairwise
  have hpq' : p < q := consecutivePairs_ordered hsorted hpq
  have hrs' : r < s := consecutivePairs_ordered hsorted hrs
  have hleft := between_of_segment hpq' (hne p) (hne q) hy
  have hright := between_of_segment hrs' (hne r) (hne s) hz'
  exact consecutive_same_list_eq hsorted hpq hrs hleft.1 hleft.2 hright.1 hright.2

end IncidenceAlgebra


end

section

noncomputable section

namespace IncidenceAlgebra

open Function Set

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

/-- The position of `p` in the increasing list of the points of `P`; the least point has index
`0`. -/
def planeIndex (P : Finset Plane) (p : ↥P) : ℕ :=
  ((Fintype.orderIsoFinOfCardEq ↥P rfl).symm p).val

/-- `planeIndex P` is strictly increasing for the order `planeOrder P`. -/
theorem planeIndex_strictMono (P : Finset Plane) : StrictMono (planeIndex P) :=
  (Fintype.orderIsoFinOfCardEq ↥P rfl).symm.strictMono

/-- The record of a crossing in `GraphDrawing.crossings`: a point of `ℝ × ℝ` and four vertices, two
for each of the two edges. -/
abbrev Crossing (P : Finset Plane) := (ℝ × ℝ) × ↥P × ↥P × ↥P × ↥P

/-- The position in `ℝ × ℝ` of each vertex of the incidence graph. -/
def planeVertices (P : Finset Plane) : ↥P → ℝ × ℝ :=
  fun p => planeCoordinates (p : Plane)

/-- The crossings of the incidence drawing, in the format of `GraphDrawing.crossings_spec`: a point
`x` that lies on the paths of two distinct edges `p q` and `r s` and is not a vertex, each edge
written with its smaller endpoint first (by `planeIndex`) and the two edges listed in
lexicographic order. -/
def planeCrossings (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :
    Set (Crossing P) :=
  { (x, p, q, r, s) |
    (planeIncidenceGraph P L).Adj p q ∧ (planeIncidenceGraph P L).Adj r s ∧
    planeIndex P p < planeIndex P q ∧ planeIndex P r < planeIndex P s ∧
    (planeIndex P p < planeIndex P r ∨
      (planeIndex P p = planeIndex P r ∧ planeIndex P q < planeIndex P s)) ∧
    ({p, q} : Set ↥P) ≠ {r, s} ∧
    x ∈ range (planeEdgePath (p : Plane) (q : Plane)) ∧
    x ∈ range (planeEdgePath (r : Plane) (s : Plane)) ∧ x ∉ range (planeVertices P) }

/-- If every line of `L` is the affine span of two points (`hline`), the set of crossings of the
incidence drawing is finite. -/
theorem planeCrossings_finite (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    (planeCrossings P L).Finite := by
  let Edges := {e : ↥P × ↥P × ↥P × ↥P //
    (planeIncidenceGraph P L).Adj e.1 e.2.1 ∧
    (planeIncidenceGraph P L).Adj e.2.2.1 e.2.2.2 ∧
    ({e.1, e.2.1} : Set ↥P) ≠ {e.2.2.1, e.2.2.2}}
  let fiber (e : Edges) : Set (Crossing P) :=
    (fun x => (x, e.val)) ''
      (range (planeEdgePath (e.val.1 : Plane) (e.val.2.1 : Plane)) ∩
      range (planeEdgePath (e.val.2.2.1 : Plane) (e.val.2.2.2 : Plane)))
  have hfiber (e : Edges) : (fiber e).Finite :=
    (planeIncidenceGraph_finite_intersection hline e.property.1 e.property.2.1
      e.property.2.2).image _
  refine (finite_iUnion hfiber).subset ?_
  rintro ⟨x, p, q, r, s⟩ hx
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hx
  obtain ⟨hpq, hrs, _, _, _, hne, hxpq, hxrs, _⟩ := hx
  exact mem_iUnion.mpr ⟨⟨(p, q, r, s), hpq, hrs, hne⟩, x, ⟨hxpq, hxrs⟩, rfl⟩

/-- The straight-line drawing of `planeIncidenceGraph P L`: each vertex is drawn at its coordinates
and each edge `p q` as the straight segment from `p` to `q` (`planeEdgePath`). The hypothesis
`hline` says that every line of `L` is the affine span of two points (not necessarily distinct); it
is what makes two edges meet in finitely many points (`planeIncidenceGraph_finite_intersection`),
so that the recorded set of crossings (`planeCrossings`) is finite. -/
def planeIncidenceDrawing (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    GraphDrawing (planeIncidenceGraph P L) := by
  classical
  exact
    { ind := planeIndex P
      ind_injective := (planeIndex_strictMono P).injective
      vertexMap := planeVertices P
      vertexMap_injective := planeCoordinates_injective.comp Subtype.coe_injective
      edgeArc := fun {u v} _ => planeEdgePath (u : Plane) (v : Plane)
      no_self_cross := fun _ _ h => planeEdgePath_injective (fun he => h.ne (Subtype.ext he))
      no_vertex_on_edge := fun _ _ _ => planeIncidenceGraph_no_vertex_on_path
      no_double_edge := fun u v _ => planeEdgePath_range_symm (u : Plane) (v : Plane)
      finite_crossings := fun _ _ _ _ => planeIncidenceGraph_finite_intersection hline
      crossings := (planeCrossings_finite P L hline).toFinset
      crossings_spec := by
        intro x p q r s
        rw [Set.Finite.mem_toFinset]
        change _ ∧ _ ∧ _ ↔ _
        exact ⟨fun ⟨h₁, h₂, hc⟩ => ⟨h₁, h₂, hc⟩, fun ⟨h₁, h₂, hc⟩ => ⟨h₁, h₂, hc⟩⟩ }

private theorem lineImages_inter_subsingleton {ℓ m : AffineSubspace ℝ Plane}
    (hℓ : ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (hm : ∃ a b : Plane, m = affineSpan ℝ ({a, b} : Set Plane)) (hne : ℓ ≠ m) :
    ((planeCoordinates '' (ℓ : Set Plane)) ∩
      (planeCoordinates '' (m : Set Plane))).Subsingleton := by
  rw [← image_inter planeCoordinates_injective]
  apply Set.Subsingleton.image
  intro x hx y hy
  by_contra hxy
  exact hne (line_eq_of_two_points hℓ hm hx.1 hy.1 hx.2 hy.2 hxy)

/-- At a crossing `(x, p, q, r, s)` of `planeIncidenceDrawing P L hline` the two edges `p q` and
`r s` have no common endpoint (`{p, q}` and `{r, s}` are disjoint): they lie on two different lines
of `L`, which meet in at most one point, and `x` is not a vertex. -/
theorem planeIncidenceDrawing_crossing_disjoint
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    {x : ℝ × ℝ} {p q r s : ↥P}
    (hx : (x, p, q, r, s) ∈ (planeIncidenceDrawing P L hline).crossings) :
    Disjoint ({p, q} : Finset ↥P) {r, s} := by
  classical
  have hc := ((planeIncidenceDrawing P L hline).crossings_spec x p q r s).mp hx
  obtain ⟨hpq, hrs, hpq', hrs', _, hdistinct, hxpq, hxrs, hxv⟩ := hc
  change planeIndex P p < planeIndex P q at hpq'
  change planeIndex P r < planeIndex P s at hrs'
  have hxpq' : x ∈ range (planeEdgePath (p : Plane) (q : Plane)) := hxpq
  have hxrs' : x ∈ range (planeEdgePath (r : Plane) (s : Plane)) := hxrs
  obtain ⟨ℓ, hℓ, hleft⟩ := planeIncidenceGraph_support
    ((planeIndex_strictMono P).lt_iff_lt.mp hpq') hpq
  obtain ⟨m, hm, hright⟩ := planeIncidenceGraph_support
    ((planeIndex_strictMono P).lt_iff_lt.mp hrs') hrs
  have hne : ℓ ≠ m := by
    intro he
    subst m
    cases planeConsecutiveOn_eq_of_intersection hleft hright hxpq' hxrs' hxv
    exact hdistinct rfl
  have endpointOn {a b w : ↥P} {k : AffineSubspace ℝ Plane}
      (hk : planeConsecutiveOn k a b) (hw : w ∈ ({a, b} : Finset ↥P)) :
      planeCoordinates (w : Plane) ∈ planeCoordinates '' (k : Set Plane) := by
    apply planeConsecutiveOn_path_subset hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with he | he
    · rw [he]
      exact ⟨0, (planeEdgePath (a : Plane) (b : Plane)).source⟩
    · rw [he]
      exact ⟨1, (planeEdgePath (a : Plane) (b : Plane)).target⟩
  apply Finset.disjoint_left.mpr
  intro w hw₁ hw₂
  apply hxv
  refine ⟨w, ?_⟩
  exact lineImages_inter_subsingleton (hline ℓ hℓ) (hline m hm) hne
    ⟨endpointOn hleft hw₁, endpointOn hright hw₂⟩
    ⟨planeConsecutiveOn_path_subset hleft hxpq', planeConsecutiveOn_path_subset hright hxrs'⟩

/-- The straight-line drawing `planeIncidenceDrawing P L hline` has at most `|L| ^ 2` crossings.
Each crossing `(x, p, q, r, s)` determines an ordered pair of different lines of `L` carrying its
two edges, and that pair determines the crossing: different lines meet in at most one point, and two
edges that are consecutive on one line share no point away from the vertices. The hypothesis `hline`
says that every line of `L` is the affine span of two points. -/
theorem planeIncidenceDrawing_numCrossings_le (P : Finset Plane)
    (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    (planeIncidenceDrawing P L hline).numCrossings ≤ L.card ^ 2 := by
  classical
  let crossings := (planeCrossings_finite P L hline).toFinset
  have memCrossings {z : Crossing P} (hz : z ∈ crossings) : z ∈ planeCrossings P L :=
    (planeCrossings_finite P L hline).mem_toFinset.mp hz
  have support (z : ↥crossings) : ∃ a : ↥L × ↥L,
      (a.1 : AffineSubspace ℝ Plane) ≠ a.2 ∧
      planeConsecutiveOn a.1 z.val.2.1 z.val.2.2.1 ∧
      planeConsecutiveOn a.2 z.val.2.2.2.1 z.val.2.2.2.2 := by
    rcases z with ⟨⟨x, p, q, r, s⟩, hz⟩
    have hc := memCrossings hz
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hc
    obtain ⟨hpq, hrs, hlt₁, hlt₂, _, hne, hxpq, hxrs, hxv⟩ := hc
    obtain ⟨ℓ, hℓ, hs₁⟩ := planeIncidenceGraph_support
      ((planeIndex_strictMono P).lt_iff_lt.mp hlt₁) hpq
    obtain ⟨m, hm, hs₂⟩ := planeIncidenceGraph_support
      ((planeIndex_strictMono P).lt_iff_lt.mp hlt₂) hrs
    refine ⟨(⟨ℓ, hℓ⟩, ⟨m, hm⟩), ?_, hs₁, hs₂⟩
    intro he
    change ℓ = m at he
    subst m
    have hpairs := planeConsecutiveOn_eq_of_intersection hs₁ hs₂ hxpq hxrs hxv
    cases hpairs
    exact hne rfl
  choose toLines toLines_spec using support
  have hinj : Injective toLines := by
    rintro ⟨⟨x, p, q, r, s⟩, hx⟩ ⟨⟨y, p', q', r', s'⟩, hy⟩ he
    have hxlines := toLines_spec ⟨(x, p, q, r, s), hx⟩
    have hylines := toLines_spec ⟨(y, p', q', r', s'), hy⟩
    let a := toLines ⟨(x, p, q, r, s), hx⟩
    rw [← he] at hylines
    have hxc := memCrossings hx
    have hyc := memCrossings hy
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hxc hyc
    obtain ⟨_, _, _, _, _, _, hxpq, hxrs, hxv⟩ := hxc
    obtain ⟨_, _, _, _, _, _, hypq, hyrs, _⟩ := hyc
    have hxy : x = y := lineImages_inter_subsingleton
      (hline a.1 a.1.property) (hline a.2 a.2.property) hxlines.1
      ⟨planeConsecutiveOn_path_subset hxlines.2.1 hxpq,
        planeConsecutiveOn_path_subset hxlines.2.2 hxrs⟩
      ⟨planeConsecutiveOn_path_subset hylines.2.1 hypq,
        planeConsecutiveOn_path_subset hylines.2.2 hyrs⟩
    subst y
    have hleft := planeConsecutiveOn_eq_of_intersection hxlines.2.1 hylines.2.1 hxpq hypq hxv
    have hright := planeConsecutiveOn_eq_of_intersection hxlines.2.2 hylines.2.2 hxrs hyrs hxv
    apply Subtype.ext
    cases hleft
    cases hright
    rfl
  change crossings.card ≤ L.card ^ 2
  simpa only [Fintype.card_coe, Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective toLines hinj

/-- The crossing number of `planeIncidenceGraph P L` is at most `|L| ^ 2` (in `ℕ∞`), because the
straight-line drawing `planeIncidenceDrawing P L hline` has at most `|L| ^ 2` crossings
(`planeIncidenceDrawing_numCrossings_le`). The hypothesis `hline` says that every line of `L` is the
affine span of two points. -/
theorem planeIncidenceGraph_crossingNumber_le (P : Finset Plane)
    (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    CrossingNumber (planeIncidenceGraph P L) ≤ ((L.card ^ 2 : ℕ) : ℕ∞) :=
  (iInf_le _ (planeIncidenceDrawing P L hline)).trans
    (by exact_mod_cast planeIncidenceDrawing_numCrossings_le P L hline)

end IncidenceAlgebra



end

end

end MathlibExt.Geometry.SzemerediTrotter
