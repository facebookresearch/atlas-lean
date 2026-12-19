/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Scripts
import Mathlib.Tactic.Ring

/-!
# Attaining a cycle's potential

Read the actual permutation in cyclic order starting at a cheapest member. A fixed
point is represented by a one-item word, in contrast to the empty list returned for
it by `Perm.toList`. Compare both computed script bills; a strictly cheaper borrowed
script automatically has a helper outside the cycle, even with tied minima.
-/

public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv Equiv.Perm Equiv.Perm.ItemCost _root_.Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Read one full orbit from its chosen pivot**, including the pivot for a fixed point.

Source: Mathlib `Perm.toList`, with the singleton convention made explicit here. -/
@[expose] def around (p : Perm α) (a : α) := a :: (p.toList a).tail

/-- **The cyclic word has no duplicate IDs, exactly the orbit as its set, and its cyclic
permutation is the actual cycle factor of the input.**

Source: Mathlib `nodup_toList`, `mem_toList_iff` and `formPerm_toList`. -/
theorem around_spec (p : Perm α) (a : α) : (around p a).Nodup ∧
    (around p a).toFinset = orbitSet p a ∧ (around p a).formPerm = p.cycleOf a := by
  by_cases fixed : p a = a
  · have nil := toList_eq_nil_iff.mpr (notMem_support.mpr fixed)
    have one := (cycleOf_eq_one_iff p).mpr fixed
    simp only [around,nil,List.tail_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_self,true_and,List.formPerm_singleton,one,and_true]
    ext x
    rw [List.mem_toFinset,List.mem_singleton,mem_orbit]
    exact ⟨fun e => e ▸ SameCycle.refl p a,fun h => (h.eq_of_left fixed).symm⟩
  · have ma := mem_support.mpr fixed
    have eq : around p a = p.toList a := by
      have head := toList_getElem_zero p a ma
      cases h : p.toList a with
      | nil => exact (toList_eq_nil_iff.mp h ma).elim
      | cons b t =>
        unfold around; rw [h]; have ba : b = a := by simpa [h] using head
        simp [ba]
    rw [eq]; refine ⟨nodup_toList ..,?_,formPerm_toList ..⟩
    ext x; simp [mem_orbit,mem_toList_iff,ma]

omit [Fintype α] in
private theorem sum_word {β : Type*} [AddCommMonoid β] (f : α → β) (l : List α) (nd : l.Nodup) :
    ∑ a ∈ l.toFinset, f a = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.toFinset_cons,nd.notMem,ih nd.of_cons]

/-- **The cheaper of the two explicit cycle scripts.** Ties choose the internal star.
The helper `z` will be a globally cheapest ID; `a` is a cheapest ID of this cycle.

Source: two-pivot construction developed here. -/
def chooseCycle (w : α → ℕ) (z a : α) (xs : List α) :=
  if bill w (star a xs) ≤ bill w (borrow z a xs) then star a xs else borrow z a xs

omit [Fintype α] [DecidableEq α] in
private theorem choose_bill (w : α → ℕ) (z a : α) (xs : List α) :
    bill w (chooseCycle w z a xs) = min (bill w (star a xs)) (bill w (borrow z a xs)) := by
  rw [chooseCycle]; split <;> rename_i h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

omit [Fintype α] in
/-- **The chosen script realizes the cycle at its precise potential contribution.**
When the external bill is strictly less, the helper cannot already belong to the
cycle: an equally light internal pivot would remove the benefit of borrowing. This
also covers singleton cycles, zero costs and ties between different IDs.

Source: cycle construction and bill comparison proved here. -/
theorem chooseCycle_spec (w : α → ℕ) (z a : α) (xs : List α) (nd : (a::xs).Nodup)
    (pivot : ∀ t ∈ a::xs, w a ≤ w t) (cheap : ∀ t, w z ≤ w t) :
    product (chooseCycle w z a xs) = (a::xs).formPerm ∧
      (bill w (chooseCycle w z a xs) : ℤ) = block w (w z) (a::xs).toFinset := by
  constructor
  · unfold chooseCycle; split
    · exact product_star a xs nd
    next h => apply product_borrow _ _ _ nd; intro m
              have eq := le_antisymm (pivot _ m) (cheap _)
              rw [bill_star,bill_borrow,eq,Nat.add_mul] at h; omega
  · let C := (a::xs).toFinset
    have ma : a ∈ C := by simp [C]
    obtain ⟨⟨v,mv,ev⟩,lo⟩ := light_spec w ⟨a,ma⟩
    have low : light w C = w a := le_antisymm (lo _ ma) (ev ▸ pivot v (List.mem_toFinset.mp mv))
    have card : C.card = xs.length+1 := List.toFinset_card_of_nodup nd
    have mass : ∑ x ∈ C, (w x : ℤ) = (w a : ℤ) + (xs.map w).sum := by
      rw [sum_word _ _ nd]; simp [Function.comp_def]
    rw [choose_bill,bill_star,bill_borrow,Nat.cast_min]; change _ = block w (w z) C
    rw [block,low,card,mass,adjust,add_min]; push_cast; apply congrArg₂ min <;> ring

end Cslib.Algorithms.Lean.ItemSwap
