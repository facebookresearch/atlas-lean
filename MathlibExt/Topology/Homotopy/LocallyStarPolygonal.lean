/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SegmentPaths
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.LocallyFinite
import MathlibExt.Topology.Homotopy.PathOpenCoverGrid

/-!
# Polygonal representatives of paths in locally star-shaped subspaces

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Exercise 4, printed p. 38.
-/

public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

namespace Set

/-- **Relative star-shaped neighborhoods in a subspace.**
A subset $S$ is locally star-shaped if each of its points has a neighborhood in $S$ which
is star-shaped about some center. The center need not be the point itself, and the
neighborhood need not be open in the ambient space or in $S$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, uses this condition for subspaces of
Euclidean space. The definition here also applies in real topological vector spaces. -/
def HasStarNeighborhoods (S : Set E) : Prop :=
  ∀ x : S, ∃ (T : Set E) (c : E), T ⊆ S ∧ Subtype.val ⁻¹' T ∈ 𝓝 x ∧ StarConvex ℝ c T

-- Work with the relative interiors, not the ambient interiors of the carriers.
private def carrierOpen {S : Set E} (T : S → Set E) (x : S) : Opens S :=
  ⟨interior (Subtype.val ⁻¹' T x), isOpen_interior⟩

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private lemma carrierCover {S : Set E} {T : S → Set E} (hn : ∀ x, Subtype.val ⁻¹' T x ∈ 𝓝 x) :
    IsOpenCover (carrierOpen T) := by
  apply IsOpenCover.of_sets; apply eq_univ_of_forall; intro x
  exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hn x)⟩

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private lemma cell_mem {S : Set E} {T : S → Set E} {a b : S} {p : Path a b}
    (G : SubordinatePathGrid (carrierOpen T) p) (i : Fin (G.extraCells + 1)) (t : I) :
    ((G.cell i) t).val ∈ T (G.label i) :=
  interior_subset (s := (Subtype.val ⁻¹' T (G.label i) : Set S))
    (G.cell_range_subset i (mem_range_self t))

-- A path's grid may have many cells. Gluing endpoint-fixed homotopies on them gives
-- an endpoint-fixed homotopy of the whole path, including the reparametrization.
private lemma glue {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    {n : ℕ} (t : Fin (n + 1) → I)
    (h₀ : t 0 = 0) (h₁ : t (Fin.last n) = 1)
    (P : (i : Fin n) → Path (p (t i.castSucc)) (p (t i.succ)))
    (hP : ∀ i, (p.subpath (t i.castSucc) (t i.succ)).Homotopic (P i)) :
    p.Homotopic ((Path.concat (p ∘ t) P).cast
      (by simp [h₀]) (by simp [h₁])) := by
  have ha : a = p (t 0) := by rw [h₀, p.source]
  have hb : b = p (t (Fin.last n)) := by rw [h₁, p.target]
  have h := (Path.Homotopic.concat_subpath p t).symm.trans
    (Path.Homotopic.concat_hcomp (p ∘ t) _ P hP)
  have eq : (p.subpath (t 0) (t (Fin.last n))).cast ha hb = p := by
    apply Path.ext; funext s
    change p (Set.Icc.convexComb (t 0) (t (Fin.last n)) s) = p s
    rw [h₀, h₁]; simp
  have h' := h.pathCast ha hb
  rw [eq] at h'; exact h'

/-- **Every path in a locally star-shaped subspace has a polygonal representative.**
In a subspace with star-shaped neighborhoods, every path is homotopic, with both
endpoints fixed and throughout the subspace, to a finite concatenation of affinely
parametrized straight segments. There is no convexity assumption on the whole subspace.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.1, Exercise 4, p. 38, for subspaces of Euclidean space. The real topological vector
space formulation is derived here. -/
theorem HasStarNeighborhoods.exists_polygonal {S : Set E} (hS : HasStarNeighborhoods S)
    {a b : S} (p : Path a b) : ∃ q : Path a b, Path.SegmentGenerated q ∧ p.Homotopic q := by
  choose T c hTS hn hs using hS
  obtain ⟨G⟩ := exists_subordinatePathGrid (carrierOpen T) (carrierCover hn) p
  have cell (k : Fin (G.extraCells + 1)) :
      ∃ q, Path.SegmentGenerated q ∧ (G.cell k).Homotopic q := by
    obtain ⟨hc, h₁, h₂, hom⟩ :=
      Path.homotopic_via_starCenter (hs _) (hTS _) (G.cell k) (cell_mem G k)
    exact ⟨_, (Path.SegmentGenerated.segmentIn _ _ _).join (.segmentIn _ _ _), hom⟩
  choose P hP hom using cell
  have ha : a = p (G.time 0) := by rw [G.time_zero, p.source]
  have hb : b = p (G.time (Fin.last (G.extraCells + 1))) := by rw [G.time_last, p.target]
  exact ⟨(Path.concat (p ∘ G.time) P).cast ha hb,
    (Path.SegmentGenerated.concat (p ∘ G.time) P hP).pathCast ha hb,
    glue p G.time G.time_zero G.time_last P hom⟩

/-- **An open-set path can be straightened using only chords between sampled points.**
For a path in an open subset of a locally convex real space there is a strictly increasing
finite subdivision from zero to one such that each chord between successive samples is
in the open set. The concatenation of these chords is homotopic to the original path
there, keeping its endpoints fixed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, poses the open Euclidean case. Using
only sampled vertices, and the locally convex formulation, are derived here. -/
theorem _root_.IsOpen.exists_chord_subdivision [LocallyConvexSpace ℝ E] {S : Set E}
    (ho : IsOpen S) {a b : S} (p : Path a b) :
    ∃ (n : ℕ) (t : Fin (n + 2) → I), StrictMono t ∧ ∃ (h₀ : t 0 = 0)
      (h₁ : t (Fin.last (n + 1)) = 1)
      (hc : ∀ i : Fin (n + 1), segment ℝ (p (t i.castSucc)).val (p (t i.succ)).val ⊆ S),
      p.Homotopic ((Path.concat (p ∘ t) (fun i => Path.segmentIn _ _ (hc i))).cast
        (by simp [h₀]) (by simp [h₁])) := by
  choose T ht hTS using fun x : S =>
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x.val).mem_iff.mp (ho.mem_nhds x.property)
  obtain ⟨G⟩ := exists_subordinatePathGrid (carrierOpen T) (carrierCover fun x =>
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ht x).1) p
  have cell (i : Fin (G.extraCells + 1)) := Path.homotopic_chord_of_convex (ht (G.label i)).2
    (hTS _) (G.cell i) (cell_mem G i)
  choose H hom using cell
  refine ⟨_, G.time, G.time_strictMono, G.time_zero, G.time_last, fun i => (H i).trans (hTS _), ?_⟩
  exact glue p G.time G.time_zero G.time_last _ hom

/-- **Open subsets of a locally convex real space have polygonal path representatives.**
Every continuous path in an open subset of a locally convex real topological vector space
is homotopic inside that subset to a finite concatenation of straight segments with the
same endpoints, keeping the endpoints fixed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.1, Exercise 4, p. 38, for open sets in Euclidean space. The locally convex formulation
is derived here. -/
theorem _root_.IsOpen.exists_polygonal_path [LocallyConvexSpace ℝ E] {S : Set E}
    (ho : IsOpen S) {a b : S} (p : Path a b) :
    ∃ q : Path a b, Path.SegmentGenerated q ∧ p.Homotopic q := by
  obtain ⟨_, t, _, _, _, h, hp⟩ := ho.exists_chord_subdivision p
  exact ⟨_, (Path.SegmentGenerated.concat (p ∘ t) _
    (fun i => Path.SegmentGenerated.segmentIn _ _ (h i))).pathCast _ _, hp⟩

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- **A locally finite union of closed convex sets has star-shaped neighborhoods.**
Every point of a union of a locally finite family of closed convex sets has a star-shaped
neighborhood in the union.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, poses the finite closed convex union
case in Euclidean space. The locally finite version is derived here. -/
theorem _root_.LocallyFinite.hasStarNeighborhoods_iUnion {ι : Type*} {C : ι → Set E}
    (hfin : LocallyFinite C) (hcl : ∀ i, IsClosed (C i)) (hc : ∀ i, Convex ℝ (C i)) :
    HasStarNeighborhoods (⋃ i, C i) := by
  intro x
  let T := ⋃ i : {i // x.val ∈ C i}, C i.val
  have hsub : T ⊆ ⋃ i, C i := iUnion_subset (fun i => subset_iUnion C i.val)
  refine ⟨T, x.val, hsub, ?_, starConvex_iUnion (fun i => (hc i.val).starConvex i.property)⟩
  have h := continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hfin.iInter_compl_mem_nhds hcl x.val)
  apply mem_of_superset h
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
  have hxi : x.val ∈ C i := by
    by_contra hn; exact mem_iInter₂.mp hy i hn hi
  exact mem_iUnion.mpr ⟨⟨i, hxi⟩, hi⟩

/-- **Paths in finite unions of closed convex sets are homotopic to polygonal paths.**
Every path in a finite union of closed convex sets is homotopic in the union, keeping its
endpoints fixed, to a finite concatenation of straight segments.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.1, Exercise 4, p. 38, for subsets of Euclidean space. The real topological vector
space generalization is derived here. -/
theorem exists_polygonal_path_iUnion_of_finite {ι : Type*} [Finite ι] (C : ι → Set E)
    (hcl : ∀ i, IsClosed (C i)) (hc : ∀ i, Convex ℝ (C i)) {a b : ⋃ i, C i} (p : Path a b) :
    ∃ q : Path a b, Path.SegmentGenerated q ∧ p.Homotopic q :=
  ((locallyFinite_of_finite C).hasStarNeighborhoods_iUnion hcl hc).exists_polygonal p

end Set
