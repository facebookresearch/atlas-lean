/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Four marked internal direct products of the unit group modulo sixteen

The tables of powers distinguish two order-four subgroups. Of the three involutions,
one belongs to both subgroups, and either of the other two provides a complementary
cyclic factor. Uniqueness of the product coordinates expresses internal directness.
-/

namespace MathlibExt.NumberTheory

private lemma mem_four {G : Type*} [Group G] [Finite G] {x y : G}
    (h : orderOf x = 4) : y ∈ Subgroup.zpowers x ↔ ∃ i : Fin 4, x^i.val = y := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf,h]; simp [Finset.mem_image,Finset.mem_range,Fin.exists_iff]

/-- **Two different cyclic complements split each of two order-four subgroups modulo 16.**
In $(\mathbb Z/16\mathbb Z)^\times$ the elements $3$ and $5$ have order $4$, with
$\langle3\rangle=\{1,3,9,11\}$ and $\langle5\rangle=\{1,5,9,13\}$, and the elements of order $2$ are
$7$, $9$ and $15$. The group is the internal direct product $\langle a\rangle\times\langle b\rangle$
for each choice of $a\in\{3,5\}$ and $b\in\{7,-1\}$.

Source: Keith Conrad, *Decomposition of finite abelian groups*, Example 3.7, p. 4,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/finite-abelian.pdf>. -/
public theorem four_internal_splittings_of_units_mod_sixteen :
    let a := ZMod.unitOfCoprime (n := 16) 3 (by decide)
    let b := ZMod.unitOfCoprime (n := 16) 5 (by decide)
    let c := ZMod.unitOfCoprime (n := 16) 7 (by decide)
    let d : (ZMod 16)ˣ := -1
    orderOf a = 4 ∧ orderOf b = 4 ∧
    (∀ u : (ZMod 16)ˣ, u ∈ Subgroup.zpowers a ↔ (u : ZMod 16) ∈ ({1,3,9,11} : Finset _)) ∧
    (∀ u : (ZMod 16)ˣ, u ∈ Subgroup.zpowers b ↔ (u : ZMod 16) ∈ ({1,5,9,13} : Finset _)) ∧
    (∀ u : (ZMod 16)ˣ, orderOf u = 2 ↔ (u : ZMod 16) ∈ ({7,9,15} : Finset _)) ∧
    ∀ x ∈ ({a,b} : Finset _), ∀ y ∈ ({c,d} : Finset _),
      Function.Bijective (fun ij : Fin 4 × Fin 2 ↦ x^ij.1.val * y^ij.2.val) := by
  intro a b c d
  have oa : orderOf a = 4 := by
    apply (orderOf_eq_iff (by decide)).mpr; refine ⟨by decide,?_⟩
    intro m hm hm'; interval_cases m <;> decide
  have ob : orderOf b = 4 := by
    apply (orderOf_eq_iff (by decide)).mpr; refine ⟨by decide,?_⟩
    intro m hm hm'; interval_cases m <;> decide
  refine ⟨oa,ob,?_,?_,?_,?_⟩
  · intro u; rw [mem_four oa]; revert u; decide
  · intro u; rw [mem_four ob]; revert u; decide
  · intro u; rw [orderOf_eq_iff (by decide : 0 < 2)]
    have short : (∀ m, m < 2 → 0 < m → u^m ≠ 1) ↔ u ≠ 1 := by
      constructor
      · intro h; simpa using h 1 (by decide) (by decide)
      · intro h m hm hm'; have : m=1 := by omega
        simpa [this] using h
    rw [short]; revert u; decide
  · intro x hx y hy; simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

end MathlibExt.NumberTheory
