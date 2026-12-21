/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Length
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Euclidean complements of countably many affine flats or points
-/

public noncomputable section
open Set Module
namespace Topology.PolygonalDetours

/-- **Deleting countably many codimension-two-or-higher flats preserves polygonal connectivity.**
In Euclidean $n$-space, remove a countable family of affine subspaces whose directions have
dimension at most $n-2$ (in the sense $\dim F+2\le n$). The complement is nonempty and
path-connected. Any two surviving points can be joined there by two straight segments, allowing
a degenerate segment.

Source: Polygonal connectivity is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.25x, printed p. 80.
The uniform two-segment bound is derived here. -/
theorem euclidean_flats {n : ℕ} {ι : Type*} [Countable ι]
    (F : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ n) :
    let R := (⋃ i, (F i : Set (EuclideanSpace ℝ (Fin n))))ᶜ
    IsPathConnected R ∧ ∀ x ∈ R, ∀ y ∈ R, ∃ z,
      range ((Path.segment x z).trans (Path.segment z y)) ⊆ R := by
  intro R
  have g : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using gap
  have ne : R.Nonempty := by
    obtain ⟨z, hz⟩ := (generic_bends F (P := ∅) countable_empty g (by simp)).1.nonempty
    exact ⟨z, fun h => (mem_iUnion.mp h).elim fun i hi => (mem_bends.mp hz).1 i hi⟩
  have two (x : _) (hx : x ∈ R) (y : _) (hy : y ∈ R) :
      ∃ z, range ((Path.segment x z).trans (Path.segment z y)) ⊆ R := by
    obtain ⟨z, _, _, _, path⟩ := short_detour F (P := ∅) countable_empty g (by simp) isOpen_univ
      convex_univ (x := x) (y := y) ⟨trivial, hx⟩ ⟨trivial, hy⟩ zero_lt_one
    exact ⟨z, fun w hw => (path hw).2⟩
  refine ⟨isPathConnected_iff.mpr ⟨ne, ?_⟩, two⟩
  intro x hx y hy; obtain ⟨z, path⟩ := two x hx y hy
  exact ⟨(Path.segment x z).trans (Path.segment z y), range_subset_iff.mp path⟩

/-- **The plane minus a countable set admits two-segment paths.**
Any two surviving points in the Euclidean plane after removing a countable set can be joined
by a pair of straight segments lying entirely in the complement. The complement is
path-connected, with no closedness or discreteness condition on the removed set.

Source: Polygonal connectivity is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.24x, printed p. 80.
The exercise asks for polygonal connectivity; the conclusion here specifies at most two segments. -/
theorem plane_points {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : D.Countable) :
    IsPathConnected Dᶜ ∧ ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ,
      ∃ z, range ((Path.segment x z).trans (Path.segment z y)) ⊆ Dᶜ := by
  let : Countable D := hD.to_subtype
  let F (d : D) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := {d.val}
  have gap (d : D) : finrank ℝ (F d).direction + 2 ≤ 2 := by simp [F]
  have eq : (⋃ d, (F d : Set (EuclideanSpace ℝ (Fin 2)))) = D := by ext; simp [F]
  have h := (euclidean_flats F gap).2
  rw [eq] at h
  refine ⟨hD.isPathConnected_compl_of_one_lt_rank (one_lt_rank_of_one_lt_finrank ?_), h⟩
  simp

end Topology.PolygonalDetours
