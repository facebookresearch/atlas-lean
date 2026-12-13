/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# Segment obstructions and their affine hulls
-/

public section
open Set AffineSubspace Module
open scoped unitInterval
namespace Topology.PolygonalDetours

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[expose]
def shadow (K : Set E) (x : E) : Set E := {z | (segment ℝ x z ∩ K).Nonempty}

/-- **Bends whose segment hits an affine flat lie in the span of the flat and the endpoint.**
In a real vector space let $x$ be outside an affine subspace $F$. If the segment from $x$ to
$z$ intersects $F$, then $z$ belongs to the affine span of $F\cup\{x\}$. This is containment,
not an assertion that every point of that span gives an obstructed segment.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problems 14.24x–14.25x, printed p. 80. -/
theorem shadow_subset (F : AffineSubspace ℝ E) {x : E} (outside : x ∉ F) :
    shadow (F : Set E) x ⊆ affineSpan ℝ (insert x (F : Set E)) := by
  rintro z ⟨p, hseg, hp⟩
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨t, _, eq⟩ := hseg
  have ht : t ≠ 0 := by
    rintro rfl; simp only [AffineMap.lineMap_apply_zero] at eq; exact outside (eq ▸ hp)
  have hx := subset_affineSpan ℝ (insert x (F : Set E)) (mem_insert x _)
  have hq := subset_affineSpan ℝ (insert x (F : Set E)) (mem_insert_of_mem x hp)
  have hz := AffineMap.lineMap_mem (t⁻¹) hx hq
  rw [← eq, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht, AffineMap.lineMap_apply_one] at hz
  exact hz

lemma proper_span (F : AffineSubspace ℝ E) (x : E)
    (gap : finrank ℝ F.direction + 2 ≤ finrank ℝ E) : affineSpan ℝ (insert x (F : Set E)) ≠ ⊤ := by
  intro top
  have dim := finrank_vectorSpan_insert_le F x
  rw [← direction_affineSpan, top, direction_top, finrank_top] at dim
  omega

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Meeting a closed obstacle along a segment is closed in the two endpoints.**
In a real topological vector space, the set of ordered pairs $(x,z)$ whose closed segment meets
a given closed set is closed in the product topology.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problems 14.24x–14.25x, printed p. 80. -/
theorem closed_incidence {K : Set E} (hK : IsClosed K) :
    IsClosed {q : E × E | q.2 ∈ shadow K q.1} := by
  let f (w : (E × E) × I) := AffineMap.lineMap w.1.1 w.1.2 (w.2 : ℝ)
  have cont : Continuous f := by unfold f; simp only [AffineMap.lineMap_apply_module]; fun_prop
  have eq : Prod.fst '' (f ⁻¹' K) = {q : E × E | q.2 ∈ shadow K q.1} := by
    ext ⟨x, z⟩; constructor
    · rintro ⟨⟨_, t⟩, h, rfl⟩; exact ⟨_, lineMap_mem_segment ℝ _ _ t.property, h⟩
    · rintro ⟨p, hp, hK⟩; rw [segment_eq_image_lineMap] at hp
      obtain ⟨t, ht, rfl⟩ := hp; exact ⟨((x, z), ⟨t, ht⟩), hK, rfl⟩
  rw [← eq]; exact isClosedMap_fst_of_compactSpace _ (hK.preimage cont)

lemma closed_shadow {K : Set E} (hK : IsClosed K) (x : E) : IsClosed (shadow K x) :=
  (closed_incidence hK).preimage
    (continuous_const.prodMk continuous_id : Continuous fun z : E => (x, z))

end Topology.PolygonalDetours
