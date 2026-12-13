/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Robust allocation under bankwise address loss

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash addressing, p. 67. Vadhan discusses assigning keys to table addresses without
collisions. Eligibility lists, separate rack faults and the exact recourse capacity are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RackFaultDirectoryHallPrice
open Finset

/-- **Two-bank directory fit after the failed addresses are announced.** A key has
a finite menu of allowed left and right addresses. Each surviving address provides
$k$ distinct slots. Injectivity means that no slot is used by two keys. Allocation
may change with the failures; an outage affects an entire address, not one slot.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash addressing, p. 67. Vadhan uses hash addresses in a static table. This
two-bank assignment with post-outage recourse is defined here. -/
def fits {I A B : Type*} [DecidableEq A] [DecidableEq B] (L : I → Finset A) (R : I → Finset B)
    (d : Finset A) (e : Finset B) (k : ℕ) :=
  ∃ f : I → (A ⊕ B) × Fin k,Function.Injective f ∧ ∀ i,(f i).1∈(L i\d).disjSum (R i\e)

private theorem worst {X : Type*} [DecidableEq X] (S : Finset X) :
    ∃ d : Finset X,d.card≤1 ∧ (S\d).card=S.card-1 := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h; exact ⟨{i},by simp,by rw [sdiff_singleton_eq_erase,card_erase_of_mem hi]⟩
  · rw [not_nonempty_iff_eq_empty.mp h]; exact ⟨∅,by simp⟩

/-- **Worst rack failures reduce to rounded densities of original key subsets.**
All key and address sets are finite. Choose at most one failed address in each bank,
independently. For any set of keys count the union of its eligible addresses separately in each
bank, then subtract one from each count, flooring at zero. A nonempty key set with zero
survivors makes all capacities infeasible. Otherwise the largest of the subset size/survivor
ratios rounded up gives the least uniform capacity, attained for every outage. Empty key sets
and empty banks need no separate conventions beyond natural subtraction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash addressing, p. 67. Vadhan considers collision-free address allocation. The
two-rack worst-case reduction and exact common-capacity price are derived here. -/
theorem price {I A B : Type*} [Fintype I] [DecidableEq A] [DecidableEq B]
    (L : I → Finset A) (R : I → Finset B) :
    let survive := fun S : Finset I ↦ ((S.biUnion L).card-1)+((S.biUnion R).card-1)
    let possible := ∀ S : Finset I,S.Nonempty → 0<survive S
    let cost := (univ : Finset (Finset I)).sup (fun S ↦ (S.card+survive S-1)/survive S)
    let ok := fun k ↦ ∀ d : Finset A,∀ e : Finset B,d.card≤1 → e.card≤1 → fits L R d e k
    (∀ k,ok k ↔ possible ∧ cost≤k) ∧ ((∃ k,ok k) ↔ possible) := by
  classical
  intro survive possible cost ok
  have hall (d : Finset A) (e : Finset B) k : fits L R d e k ↔ ∀ S : Finset I,
      S.card≤(((S.biUnion L\d).card+(S.biUnion R\e).card)*k) := by
    let slots := fun i ↦ ((L i\d).disjSum (R i\e)) ×ˢ (univ : Finset (Fin k))
    have key (S : Finset I) : S.biUnion slots=
        ((S.biUnion L\d).disjSum (S.biUnion R\e)) ×ˢ univ := by
      ext t; obtain ⟨a,b⟩ := t; cases a <;> simp [slots,Finset.mem_biUnion] <;> aesop
    have ht := all_card_le_biUnion_card_iff_existsInjective' slots
    simp only [key,card_product,card_disjSum,card_univ,Fintype.card_fin] at ht
    simpa only [fits,slots,mem_product,mem_univ,and_true] using ht.symm
  have key k : ok k ↔ ∀ S : Finset I,S.card≤survive S*k := by
    constructor
    · intro all S; obtain ⟨d,cd,l⟩ := worst (S.biUnion L); obtain ⟨e,ce,r⟩ := worst (S.biUnion R)
      have h := (hall d e k).mp (all d e cd ce) S; rw [l,r] at h; exact h
    · intro cuts d e cd ce; apply (hall d e k).mpr; intro S; apply (cuts S).trans
      apply Nat.mul_le_mul_right; have l := card_le_card_sdiff_add_card (s:=S.biUnion L) (t:=d)
      have r := card_le_card_sdiff_add_card (s:=S.biUnion R) (t:=e); dsimp [survive]; omega
  have main k : ok k ↔ possible ∧ cost≤k := by
    have price : cost≤k ↔ ∀ S : Finset I,(S.card+survive S-1)/survive S≤k := by
      constructor
      · intro h S
        exact (le_sup (f:=fun S : Finset I ↦ (S.card+survive S-1)/survive S) (mem_univ S)).trans h
      · intro h; exact Finset.sup_le (fun S _ ↦ h S)
    rw [key,price]; constructor
    · intro cuts; constructor
      · intro S nn; have h := cuts S; have q := card_pos.mpr nn
        by_contra! z; rw [Nat.le_zero.mp z,zero_mul] at h; omega
      · intro S; by_cases z : survive S=0
        · simp [z]
        · rw [Nat.div_le_iff_le_mul (Nat.pos_of_ne_zero z)]; have v := cuts S
          rw [Nat.mul_comm] at v; omega
    · rintro ⟨good,h⟩ S; by_cases nn : S.Nonempty
      · have pos := good S nn; have card := card_pos.mpr nn
        have v := (Nat.div_le_iff_le_mul pos).mp (h S); rw [Nat.mul_comm k] at v; omega
      · rw [not_nonempty_iff_eq_empty.mp nn]; simp
  refine ⟨main,?_⟩; exact ⟨fun ⟨k,h⟩ ↦ ((main k).mp h).1,fun h ↦ ⟨cost,(main cost).mpr ⟨h,le_rfl⟩⟩⟩

end MathlibExt.Combinatorics.RackFaultDirectoryHallPrice
