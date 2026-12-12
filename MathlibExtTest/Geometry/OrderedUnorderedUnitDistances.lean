/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.OrderedUnorderedUnitDistances

/-! # Tests for ordered and unordered unit-distance counts -/

open MathlibExt.Geometry.OrderedUnorderedUnitDistances

namespace MathlibExtTest.Geometry.OrderedUnorderedUnitDistances

-- Two points at unit distance determine exactly one unordered unit-distance pair.
example (a b : EuclideanSpace ℝ (Fin 2)) (hab : dist a b = 1) :
    unitDistNum {a, b} = 1 := by
  have hne : a ≠ b := by
    rintro rfl
    simp at hab
  have hcard : ((({a, b} : Finset _).product {a, b}).filter
      fun pair => dist pair.1 pair.2 = 1).card = 2 := by
    have hset : ((({a, b} : Finset _).product {a, b}).filter
      fun pair => dist pair.1 pair.2 = 1) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hd⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp at hd
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · simp at hd
      · rintro (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)
        · rw [hx1, hy1]
          exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hab⟩
        · rw [hx2, hy2]
          exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, (dist_comm b a).trans hab⟩
    have hnotmem : (a, b) ∉ ({(b, a)} : Finset _) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => hne h.1
    rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_singleton]
  have hord := ordered_unit_distance_count {a, b}
  rw [hcard] at hord
  omega

-- A singleton has no unit-distance pairs.
example (a : EuclideanSpace ℝ (Fin 2)) : unitDistNum {a} = 0 := by
  have hcard : ((({a} : Finset _).product {a}).filter
      fun pair => dist pair.1 pair.2 = 1).card = 0 := by
    suffices h : ((({a} : Finset _).product {a}).filter
      fun pair => dist pair.1 pair.2 = 1) = ∅ by
      rw [h, Finset.card_empty]
    ext ⟨x, y⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
      Finset.mem_singleton, Finset.notMem_empty]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, hd⟩
      simp at hd
    · exact fun h => h.elim
  have hord := ordered_unit_distance_count {a}
  rw [hcard] at hord
  omega

-- The empty set has no unit-distance pairs.
example : unitDistNum (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have hord := ordered_unit_distance_count ∅
  simp only [Finset.product_eq_sprod, Finset.empty_product, Finset.filter_empty,
    Finset.card_empty] at hord
  omega

end MathlibExtTest.Geometry.OrderedUnorderedUnitDistances
