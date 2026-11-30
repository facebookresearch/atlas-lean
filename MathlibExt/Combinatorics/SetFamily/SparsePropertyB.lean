/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.Data.Finset.PropertyB

import Mathlib.Combinatorics.Hall.Finite

/-!
# Property B of sparse set families

For a finite family of finite sets of natural numbers, all of size at least two, suppose that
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

/-- For pairs, `c = 1` is the greatest working sparsity constant
(established). -/
def pairsOptimumOne : Prop :=
  IsGreatest {c : ℝ | SparseImpliesPropertyB 2 c} 1

-- A nonempty subfamily has a nonempty union containing all of its members, so Hall applies.
private theorem exists_injective_head {F : Finset (Finset ℕ)}
    (hsize : ∀ A ∈ F, 2 ≤ A.card)
    (hsparse : ∀ X : Finset ℕ, X.Nonempty → (F.filter (· ⊆ X)).card < X.card) :
    ∃ head : F → ℕ, Function.Injective head ∧ ∀ A, head A ∈ A.val := by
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

private theorem sparse_implies_propertyB_one : SparseImpliesPropertyB 2 1 := by
  intro F hsize hsparse
  have hsparse' (U : Finset ℕ) (hU : U.Nonempty) : (F.filter (· ⊆ U)).card < U.card := by
    exact_mod_cast (show ((F.filter (· ⊆ U)).card : ℝ) < (U.card : ℝ) by
      simpa only [one_mul] using hsparse U hU)
  obtain ⟨head, hhead, hmem⟩ := exists_injective_head hsize hsparse'
  -- Outside `U`, colours are fixed, and every head outside `U` has an opposite-colour witness.
  let Valid (U : Finset ℕ) (colour : ℕ → Fin 2) : Prop :=
    ∀ A : F, head A ∉ U → ∃ y ∈ A.val, y ∉ U ∧ colour (head A) ≠ colour y
  have finish (U : Finset ℕ) (colour : ℕ → Fin 2) (h : Valid U colour) : F.HasPropertyB := by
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
        exact (card_filter_le _ _).trans_lt (hsparse' U hU)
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

/--
Resolved false: Answered negatively per erdosproblems.com/1022: 'This is false, and c_t < 2 for
all t': Wood [Wo13b] constructs, for any r ≥ 2, a triangle-free 2-degenerate r-uniform
hypergraph with chromatic number 3. The registered mainPositive is refuted; the companion
targets constantBelowTwo (c_t < 2 for every t) and pairsOptimumOne (c_2 = 1, which Erdős reports
in [Er71] was proved by Lovász) hold. This target holds: The page records c_2=1, Erdős's
conjecture which he reports in [Er71] was proved by Lovász; this is the target, stated in
formal-conjectures as erdos_1022.variants.lovasz, IsGreatest {c | SparseImpliesPropertyB 2 c} 1
(category research solved). Source: Wood [Wo13b] (triangle-free 2-degenerate r-uniform
hypergraphs with chromatic number 3; formalized in Lean), per erdosproblems.com/1022,
https://www.erdosproblems.com/1022; Lovasz (c_2 = 1, reported by Erdos in [Er71]), per
erdosproblems.com/1022, https://www.erdosproblems.com/1022. Moved from
`OpenConjectures/GraphTheory/ErdosProblem1022`.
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

end MathlibExt.GraphTheory.ErdosProblem1022Wanted
