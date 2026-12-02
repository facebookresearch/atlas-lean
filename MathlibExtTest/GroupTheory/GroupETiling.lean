/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupETiling
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt
open scoped Pointwise

-- The public predicate takes a countability instance, as required for this definition.
example : ∀ {G : Type} [Group G] [Countable G], Finset G → Set G → Prop := @IsETiling

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev a : C4 := Multiplicative.ofAdd 1
private abbrev b : C4 := Multiplicative.ofAdd 2

-- The translate of {0,1} by 2 is {2,3}, so the two translates have no common element.
private theorem separated : ({1, b} : Set C4).PairwiseDisjoint
    (fun t => t • (↑({1, a} : Finset C4) : Set C4)) := by
  have h : Disjoint (↑({1, a} : Finset C4) : Set C4) (b • ↑({1, a} : Finset C4)) := by
    rw [Set.disjoint_left]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_smul_set, smul_eq_mul]
    rintro x (rfl | rfl) ⟨y, (rfl | rfl), he⟩ <;> exact (by decide : ¬ _) he
  intro s hs t ht hst
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (hst rfl).elim
  · simpa only [Function.onFun, one_smul] using h
  · simpa only [Function.onFun, one_smul] using h.symm
  · exact (hst rfl).elim

-- The same two translates cover all four residues.
private theorem covers : ∀ x : C4, ∃ t ∈ ({1, b} : Set C4), ∃ e ∈ ({1, a} : Finset C4),
    t * e = x := by
  have h : ∀ x : C4, ∃ t ∈ ({1, b} : Finset C4), ∃ e ∈ ({1, a} : Finset C4), t * e = x := by
    decide
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    using h

example : IsETiling ({1, a} : Finset C4) ({1, b} : Set C4) :=
  isETiling_iff_exists_mul.mpr ⟨by simp, separated, {1, a}, covers⟩

-- A singleton tile at the identity alone does not cover 1 (in additive notation).
example : a ∉ ({1} : Set C4) * (↑({1} : Finset C4) : Set C4) := by
  simp [show a ≠ (1 : C4) by decide]

-- Nevertheless a single center is a tiling: the covering shape is the whole finite group.
example : IsETiling ({1} : Finset C4) ({1} : Set C4) := by
  apply isETiling_iff_exists_mul.mpr
  exact ⟨by simp, by simp [Set.PairwiseDisjoint, Set.Pairwise], Finset.univ,
    fun x => ⟨1, by simp, x, Finset.mem_univ x, one_mul x⟩⟩

-- Centers 0 and 1 have overlapping translates (both contain 1).
example : ¬ IsETiling ({1, a} : Finset C4) ({1, a} : Set C4) := by
  intro ht
  have hd := (isETiling_iff_exists_mul.mp ht).2.1 (show (1 : C4) ∈ ({1, a} : Set C4) by simp)
    (show a ∈ ({1, a} : Set C4) by simp) (show (1 : C4) ≠ a by decide)
  exact Set.disjoint_left.mp hd (show a ∈ (1 : C4) • (↑({1, a} : Finset C4) : Set C4) by simp)
    (Set.mem_smul_set.mpr ⟨1, by simp, mul_one a⟩)

example : ¬ IsETiling (∅ : Finset C4) (Set.univ : Set C4) := by
  intro ht
  simpa using (isETiling_iff_exists_mul.mp ht).1

example : ¬ IsETiling ({1} : Finset C4) (∅ : Set C4) := by
  intro ht
  obtain ⟨_, hcover⟩ := (isETiling_iff_exists_mul.mp ht).2.2
  obtain ⟨_, ht, _⟩ := hcover 1
  exact ht
