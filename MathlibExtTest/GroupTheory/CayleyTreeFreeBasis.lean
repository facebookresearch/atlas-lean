/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.CayleyTreeFreeBasis
import MathlibExt.GroupTheory.FreeBasisCayleyTree
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Tests for free generation from a Cayley tree -/

namespace CayleyTreeFreeBasisTest

open FreeGroup SimpleGraph MetaMathlibExt

private theorem shadow_eq_mulCayley {G : Type*} [Group G] (S : Set G) :
    SimpleGraph.fromRel (directedCayleyGraph S).Adj = mulCayley S := by
  ext x y
  rw [SimpleGraph.fromRel_adj, mulCayley_adj']
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨hne, s, hs, Or.inl e⟩
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨hne, s, hs, Or.inr e.symm⟩
  · rintro ⟨hne, s, hs, e | e⟩
    · exact ⟨hne, Or.inl ⟨s, hs, e⟩⟩
    · exact ⟨hne, Or.inr ⟨s, hs, e.symm⟩⟩

private theorem positive_product {ι : Type*} (i j : ι) :
    FreeGroup.of i * FreeGroup.of j ≠ 1 := by
  intro e
  let f := FreeGroup.lift (fun _ : ι ↦ FreeGroup.of ())
  exact (by decide : FreeGroup.of () * FreeGroup.of () ≠ 1) (congrArg f e)

-- The converse returns the specified generators, even for an empty or infinite index type.
private theorem recovers_generators (ι : Type*) :
    ∃ b : FreeGroupBasis (Set.range (FreeGroup.of : ι → FreeGroup ι)) (FreeGroup ι),
      ∀ i : ι, b ⟨FreeGroup.of i, ⟨i, rfl⟩⟩ = FreeGroup.of i := by
  let S := Set.range (FreeGroup.of : ι → FreeGroup ι)
  have htree : (SimpleGraph.fromRel (directedCayleyGraph S).Adj).IsTree := by
    rw [shadow_eq_mulCayley]
    exact (FreeGroupBasis.ofFreeGroup ι).isTree_mulCayley
  obtain ⟨_, b, hb⟩ := FreeGroupBasis.exists_basis_of_cayley_isTree S
    (FreeGroup.closure_range_of ι)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact positive_product i j) htree
  exact ⟨b, fun i ↦ hb ⟨_, ⟨i, rfl⟩⟩⟩

-- The same returned basis hits two different prescribed generators, not just two elements of G.
example : ∃ b : FreeGroupBasis (Set.range (FreeGroup.of : Bool → FreeGroup Bool)) (FreeGroup Bool),
    b ⟨FreeGroup.of false, ⟨false, rfl⟩⟩ = FreeGroup.of false ∧
    b ⟨FreeGroup.of true, ⟨true, rfl⟩⟩ = FreeGroup.of true ∧
    b ⟨FreeGroup.of false, ⟨false, rfl⟩⟩ ≠ b ⟨FreeGroup.of true, ⟨true, rfl⟩⟩ := by
  obtain ⟨b, hb⟩ := recovers_generators Bool
  exact ⟨b, hb false, hb true, by rw [hb false, hb true]; decide⟩

-- Rank zero: the empty set freely generates the trivial group.
example : ∃ b : FreeGroupBasis (∅ : Set PUnit) PUnit, ∀ s, b s = s.val := by
  exact (FreeGroupBasis.exists_basis_of_cayley_isTree ∅ (Subsingleton.elim _ _)
    (by simp) IsTree.of_subsingleton).2

-- In the very same tree, adding the identity gives a generating set that cannot be a basis.
-- The undirected simple shadow has discarded the generator loop.
example : (SimpleGraph.fromRel (directedCayleyGraph ({1} : Set PUnit)).Adj).IsTree ∧
    Subgroup.closure ({1} : Set PUnit) = ⊤ ∧
    ¬ ∃ b : FreeGroupBasis ({1} : Set PUnit) PUnit, ∀ s, b s = s.val := by
  refine ⟨IsTree.of_subsingleton, Subsingleton.elim _ _, ?_⟩
  rintro ⟨b, hb⟩
  let i : ({1} : Set PUnit) := ⟨1, Set.mem_singleton _⟩
  have he : b i = 1 := hb i
  exact FreeGroup.of_ne_one i (by rw [← b.repr_apply_coe i, he, _root_.map_one])

-- Löh's inverse-pair example: adding the inverse orientation preserves the entire tree,
-- but the enlarged set cannot be a free basis, even though the group is still free.
private abbrev A := Set.range (FreeGroup.of : Unit → FreeGroup Unit)

open scoped Pointwise in
example :
    (SimpleGraph.fromRel (directedCayleyGraph (A ∪ A⁻¹)).Adj).IsTree ∧
    Subgroup.closure (A ∪ A⁻¹) = ⊤ ∧
    ¬ ∃ b : FreeGroupBasis (A ∪ A⁻¹ : Set (FreeGroup Unit)) (FreeGroup Unit),
      ∀ s, b s = s.val := by
  constructor
  · rw [shadow_eq_mulCayley, mulCayley_union, mulCayley_inv, sup_idem]
    exact (FreeGroupBasis.ofFreeGroup Unit).isTree_mulCayley
  refine ⟨top_unique ?_, ?_⟩
  · rw [← FreeGroup.closure_range_of Unit]
    exact Subgroup.closure_mono Set.subset_union_left
  · rintro ⟨b, hb⟩
    let x := FreeGroup.of ()
    have hx : x ∈ A := ⟨(), rfl⟩
    let i : (A ∪ A⁻¹ : Set (FreeGroup Unit)) := ⟨x, Or.inl hx⟩
    let j : (A ∪ A⁻¹ : Set (FreeGroup Unit)) := ⟨x⁻¹, Or.inr (by simpa using hx)⟩
    apply positive_product i j
    rw [← b.repr_apply_coe i, ← b.repr_apply_coe j, ← _root_.map_mul, hb i, hb j]
    exact (congrArg b.repr (mul_inv_cancel x)).trans (_root_.map_one b.repr)

-- In Löh's order-two example even the unique nonidentity generator is not a free basis.
private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev τ : C₂ := Multiplicative.ofAdd 1

private instance : Fintype C₂ := inferInstanceAs (Fintype (ZMod 2))

example : (SimpleGraph.fromRel (directedCayleyGraph ({τ} : Set C₂)).Adj).IsTree ∧
    Subgroup.closure ({τ} : Set C₂) = ⊤ ∧
    ¬ ∃ b : FreeGroupBasis ({τ} : Set C₂) C₂, ∀ s, b s = s.val := by
  have cases_two (x : C₂) : x = 1 ∨ x = τ := by
    revert x
    decide
  have hg : (SimpleGraph.fromRel (directedCayleyGraph ({τ} : Set C₂)).Adj) = ⊤ := by
    ext x y
    rcases cases_two x with rfl | rfl <;> rcases cases_two y with rfl | rfl <;>
      simp [SimpleGraph.fromRel_adj, directedCayleyGraph, cayleyArc, τ]
  refine ⟨hg ▸ ⟨connected_top, IsAcyclic.of_card_le_two ?_⟩, top_unique ?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    decide
  · intro x _
    rcases cases_two x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  · rintro ⟨b, hb⟩
    let i : ({τ} : Set C₂) := ⟨τ, Set.mem_singleton _⟩
    apply positive_product i i
    rw [← b.repr_apply_coe i, ← _root_.map_mul, hb i]
    exact (congrArg b.repr (by decide : τ * τ = 1)).trans (_root_.map_one b.repr)

end CayleyTreeFreeBasisTest
