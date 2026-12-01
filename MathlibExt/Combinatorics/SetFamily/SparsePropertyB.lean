/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1022.lean` (Formal Conjectures):
https://github.com/google-deepmind/formal-conjectures/blob/c46d44096e5ae5cac330a549718bcc8c6dede93b/FormalConjectures/ErdosProblems/1022.lean
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the definition of `SparseImpliesPropertyB` and the statement of
`pairsOptimumOne` (`erdos_1022.variants.lovasz`).
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.Data.Finset.PropertyB

import Mathlib.Combinatorics.Hall.Finite

/-!
# Property B of sparse set families

For a finite family of finite sets, all of size at least two, suppose that
fewer than `|X|` members of the family are contained in each nonempty finite set `X`. Then there
is a two-colouring with no monochromatic member. Hall's theorem assigns a distinct head to each
member. Sparsity lets us colour a vertex that heads no entirely uncoloured member; if it heads a
member at all, we give it a colour opposite to one already present in that member. The triangle
shows that no constant larger than one works, even when all members have size exactly two.

## References

* P. Erdős, *Some unsolved problems in graph theory and combinatorial analysis*, in
  *Combinatorial Mathematics and its Applications* (Proc. Conf., Oxford, 1969), Academic Press,
  1971, pp. 97–109, Problem 17, p. 105. Erdős attributes the result to L. Lovász and gives the
  Steiner triples on seven points as the sharpness example. See also Erdős Problem 1022,
  https://www.erdosproblems.com/1022.
* P. Hall, *On Representatives of Subsets*, Journal of the London Mathematical Society
  s1-10 (1935), pp. 26–30.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem1022Wanted

open Finset

/-- `SparseImpliesPropertyB t c` asserts that every finite family `F` of
finite sets, all of size at least `t`, such that for every nonempty finite
set `X` there are `< c * |X|` many `A \in F` with `A \subseteq X`, has property B. -/
def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.filter (· ⊆ X)).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

/-- The proposition that `c = 1` is the greatest sparsity constant that forces property B
for finite families whose members have size at least two. Sharpness is already witnessed by
a family of pairs. -/
def pairsOptimumOne : Prop :=
  IsGreatest {c : ℝ | SparseImpliesPropertyB 2 c} 1

end MathlibExt.GraphTheory.ErdosProblem1022Wanted

namespace Finset

-- A nonempty subfamily has a nonempty union containing all of its members, so Hall applies.
private theorem exists_injective_head {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hsize : ∀ A ∈ F, 2 ≤ A.card)
    (hsparse : ∀ X : Finset α, X.Nonempty → (F.filter (· ⊆ X)).card < X.card) :
    ∃ head : F → α, Function.Injective head ∧ ∀ A, head A ∈ A.val := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun A : F => A.val)).mp
  intro G
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp
  have hU : (G.biUnion Subtype.val).Nonempty :=
    hG.biUnion fun A _ => card_pos.mp (by have := hsize A.val A.property; omega)
  calc
    G.card = (G.image Subtype.val).card :=
      (card_image_of_injective G Subtype.val_injective).symm
    _ ≤ (F.filter (· ⊆ G.biUnion Subtype.val)).card := by
      apply card_le_card
      rintro _ hx
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨A.property, fun _ hy => mem_biUnion.mpr ⟨A, hA, hy⟩⟩
    _ ≤ (G.biUnion Subtype.val).card := (hsparse _ hU).le

/-- **Property B from strict sparsity.** A finite family of finite sets, each of size at least
two, has a two-colouring with no monochromatic member if each nonempty finite set `X` contains
fewer than `X.card` members of the family. -/
theorem hasPropertyB_of_card_filter_subset_lt {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hsize : ∀ A ∈ F, 2 ≤ A.card)
    (hsparse : ∀ X : Finset α, X.Nonempty → (F.filter (· ⊆ X)).card < X.card) :
    F.HasPropertyB := by
  obtain ⟨head, hhead, hmem⟩ := exists_injective_head hsize hsparse
  -- Outside `U`, colours are fixed, and every head outside `U` has an opposite-colour witness.
  let Valid (U : Finset α) (colour : α → Fin 2) : Prop :=
    ∀ A : F, head A ∉ U → ∃ y ∈ A.val, y ∉ U ∧ colour (head A) ≠ colour y
  have finish (U : Finset α) (colour : α → Fin 2) (h : Valid U colour) : F.HasPropertyB := by
    induction U using Finset.strongInductionOn generalizing colour with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with rfl | hU
      · refine ⟨colour, fun A hA => ?_⟩
        let e : F := ⟨A, hA⟩
        obtain ⟨y, hy, _, hne⟩ := h e (notMem_empty _)
        exact ⟨head e, hmem e, y, hy, hne⟩
      let inside := (F.filter (· ⊆ U)).subtype (· ∈ F)
      have hinside (A : F) : A ∈ inside ↔ A.val ⊆ U := by
        simp [inside, A.property]
      have hcount : (inside.image head).card < U.card := by
        rw [card_image_of_injective _ hhead, card_subtype]
        exact (card_filter_le _ _).trans_lt (hsparse U hU)
      obtain ⟨x, hx, hxhead⟩ := exists_mem_notMem_of_card_lt_card hcount
      -- At most one edge has head `x`, and that edge meets the already coloured vertices.
      have extend (b : Fin 2)
          (hb : ∀ A : F, head A = x → ∃ y ∈ A.val, y ∉ U ∧ b ≠ colour y) :
          F.HasPropertyB := by
        apply ih (U.erase x) (erase_ssubset hx) (Function.update colour x b)
        intro A hA
        rcases eq_or_ne (head A) x with heq | hne
        · obtain ⟨y, hy, hyU, hby⟩ := hb A heq
          have hyx : y ≠ x := fun e => hyU (e.symm ▸ hx)
          exact ⟨y, hy, fun hy' => hyU (mem_of_mem_erase hy'), by
            simpa only [heq, Function.update_self, Function.update_of_ne hyx] using hby⟩
        · have hAU : head A ∉ U := fun h' => hA (mem_erase.mpr ⟨hne, h'⟩)
          obtain ⟨y, hy, hyU, hcy⟩ := h A hAU
          have hyx : y ≠ x := fun e => hyU (e.symm ▸ hx)
          exact ⟨y, hy, fun hy' => hyU (mem_of_mem_erase hy'), by
            simpa only [Function.update_of_ne hne, Function.update_of_ne hyx] using hcy⟩
      by_cases hex : ∃ A : F, head A = x
      · obtain ⟨A, hAx⟩ := hex
        have hnot : ¬ A.val ⊆ U := fun hsub =>
          hxhead (mem_image.mpr ⟨A, (hinside A).mpr hsub, hAx⟩)
        obtain ⟨y, hy, hyU⟩ := not_subset.mp hnot
        obtain ⟨b, hb⟩ : ∃ b : Fin 2, b ≠ colour y := by
          by_cases hc : colour y = 0
          · exact ⟨1, hc ▸ (by decide : (1 : Fin 2) ≠ 0)⟩
          · exact ⟨0, Ne.symm hc⟩
        exact extend b fun A' hA' => (hhead (hAx.trans hA'.symm)) ▸ ⟨y, hy, hyU, hb⟩
      · exact extend 0 fun A hAx => (hex ⟨A, hAx⟩).elim
  exact finish (F.biUnion id) (fun _ => 0) fun A hA =>
    (hA (mem_biUnion.mpr ⟨A.val, A.property, hmem A⟩)).elim

end Finset

namespace MathlibExt.GraphTheory.ErdosProblem1022Wanted

open Finset

private theorem sparse_implies_propertyB_one : SparseImpliesPropertyB 2 1 := by
  intro F hsize hsparse
  apply Finset.hasPropertyB_of_card_filter_subset_lt hsize
  intro U hU
  exact_mod_cast (show ((F.filter (· ⊆ U)).card : ℝ) < (U.card : ℝ) by
    simpa only [one_mul] using hsparse U hU)

private def triangle : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {2, 0}}

private theorem triangle_not_propertyB : ¬ triangle.HasPropertyB := by
  rintro ⟨colour, hcolour⟩
  have pair_ne (a b : ℕ) (hab : ({a, b} : Finset ℕ) ∈ triangle) : colour a ≠ colour b := by
    intro heq
    obtain ⟨x, hx, y, hy, hne⟩ := hcolour {a, b} hab
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  have h01 := pair_ne 0 1 (by decide)
  have h12 := pair_ne 1 2 (by decide)
  have h20 := pair_ne 2 0 (by decide)
  omega

private theorem triangle_card_filter_le (X : Finset ℕ) :
    (triangle.filter (· ⊆ X)).card ≤ X.card := by
  -- Orient the triangle cyclically to inject its induced edges into `X`.
  let head (A : Finset ℕ) : ℕ := if A = {0, 1} then 0 else if A = {1, 2} then 1 else 2
  have hhead (A : Finset ℕ) (hA : A ∈ triangle) : head A ∈ A := by
    simp only [triangle, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  refine card_le_card_of_injOn head (fun A hA => ?_) ?_
  · obtain ⟨hA, hAX⟩ := mem_filter.mp hA
    exact hAX (hhead A hA)
  · intro A hA B hB hAB
    have hAt := (mem_filter.mp hA).1
    have hBt := (mem_filter.mp hB).1
    simp only [triangle, mem_insert, mem_singleton] at hAt hBt
    rcases hAt with rfl | rfl | rfl <;> rcases hBt with rfl | rfl | rfl <;>
      first | rfl | exact False.elim ((by decide : head _ ≠ head _) hAB)

/-- **The optimal sparsity constant is one when all members have size at least two.**
The sparsity condition with `c = 1` forces property B for these finite families, and no larger
constant works: a triangle of pairs witnesses sharpness.

Erdős reports the result as due to Lovász; see Problem 1022, https://www.erdosproblems.com/1022.
-/
theorem pairsOptimumOne_holds : pairsOptimumOne := by
  refine ⟨sparse_implies_propertyB_one, ?_⟩
  intro c hc
  by_contra! hlt
  apply triangle_not_propertyB
  refine hc triangle ?_ fun X hX => ?_
  · intro A hA
    simp only [triangle, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  · have hXpos : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
    calc
      ((triangle.filter (· ⊆ X)).card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast triangle_card_filter_le X
      _ = 1 * (X.card : ℝ) := (one_mul _).symm
      _ < c * (X.card : ℝ) := mul_lt_mul_of_pos_right hlt hXpos

/-- **Strict sparsity is sharp for pairs.** No real constant greater than `1` forces
property B under the sparsity criterion for families whose members have size at least two. -/
theorem not_sparseImpliesPropertyB_two_of_one_lt {c : ℝ} (hc : 1 < c) :
    ¬ SparseImpliesPropertyB 2 c := fun h ↦ (not_le_of_gt hc) (pairsOptimumOne_holds.2 h)

end MathlibExt.GraphTheory.ErdosProblem1022Wanted
