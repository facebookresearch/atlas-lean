/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Perm.ItemCost.Splice
public import MathlibExt.GroupTheory.Perm.Cycle.Transposition
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Transposition scripts using an internal or borrowed pivot

Each instruction names two items, not two fixed physical slots. Replaying it exchanges
those two labels wherever they occur. An ordered cycle can be sorted about its own
pivot, or by conjugating that star of swaps through an outside helper. The borrowed
item is restored; it need not occupy its final position before this script starts.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv Equiv.Perm Equiv.Perm.ItemCost
variable {α : Type*} [DecidableEq α]

/-- **Chronological list of arbitrary item exchanges.** Each label is an original
item ID, not its transient position or its weight.

Source: named-item model here for Aizu Online Judge, problem ALDS1_6_D, "Minimum Cost Sort",
https://onlinejudge.u-aizu.ac.jp/problems/ALDS1_6_D, accessed 21 December 2026. -/
abbrev Script (α : Type*) := List (α × α)

/-- **Permutation sorted by a script.** The product is written in chronological list
order because actually applying the script multiplies the initial placement on the left
by the inverse product.

Source: Mathlib transpositions composed here as named-item instructions. -/
def product (s : Script α) : Perm α := (s.map fun (a,b) => swap a b).prod

/-- **Full traversal bill for a swap script.** A repeated item is paid for every time
it is exchanged. Prices belong to items rather than to fixed slots.

Source: additive endpoint cost of Aizu Online Judge, problem ALDS1_6_D, "Minimum Cost Sort",
https://onlinejudge.u-aizu.ac.jp/problems/ALDS1_6_D, accessed 21 December 2026; arbitrary
nonnegative item weights and arbitrary target placements are treated here. -/
def bill (w : α → ℕ) (s : Script α) : ℕ := (s.map (fun (a,b) => w a + w b)).sum

/-- **Execute the swaps against an actual placement** from slots to occupying item IDs.

Source: step-by-step replay defined here. -/
def replay (p : Perm α) (s : Script α) := s.foldl (fun f e => swap e.1 e.2 * f) p

/-- **Replay sorts a placement precisely when the script product is that placement.**
The more general equation also describes starting from an arbitrary other arrangement.

Source: chronological multiplication identity proved here. -/
theorem replay_eq (p : Perm α) (s : Script α) : replay p s = (product s)⁻¹ * p := by
  induction s generalizing p with
  | nil => simp [replay,product]
  | cons e s ih => change replay _ s = _; rw [ih]; simp [product,mul_assoc]

/-- **The potential lower-bounds every sorting script**, including ones which merge
several cycles before splitting any, self-swaps and scripts that revisit earlier states.

Source: telescoping the proved one-swap inequality on actual permutations. -/
theorem bill_lower [Fintype α] (w : α → ℕ) (g : ℕ) (lower : ∀ x, g ≤ w x) (p : Perm α)
    (s : Script α) (sorts : replay p s = 1) : potential w g p ≤ (bill w s : ℤ) := by
  induction s generalizing p with
  | nil => change p = 1 at sorts; rw [sorts,potential_one]; rfl
  | cons e s ih =>
    change replay (swap e.1 e.2 * p) s = 1 at sorts
    have bound := ih _ sorts; have step := potential_step w g lower p e.1 e.2
    simp only [bill,List.map_cons,List.sum_cons,Nat.cast_add] at bound ⊢; omega

/-- **Internal star factorization.** With the cycle written as `a` followed by `xs`,
exchange `a` with the other items in reverse cyclic order.

Source: constructive factorization from `CycleSplice.formPerm_append_heads`. -/
def star (a : α) (xs : List α) : Script α := xs.reverse.map (fun t => (a,t))

/-- **The internal star sorts exactly the represented cycle.**

Source: induction using the repository's cyclic-word splice identity. -/
theorem product_star (a : α) (xs : List α) (h : (a::xs).Nodup) :
    product (star a xs) = (a::xs).formPerm := by
  induction xs using List.reverseRecOn with
  | nil => simp [star,product]
  | append_singleton l b ih =>
    have old : (a::l).Nodup := List.Nodup.of_append_left (l₂ := [b]) h
    change _ = ((a::l)++[b]).formPerm; rw [CycleSplice.formPerm_append_heads a b l [] h]
    simpa [star,product,List.reverse_append] using congrArg (swap a b * ·) (ih old)

omit [DecidableEq α] in
/-- **Cost of the local star.** Each nonpivot item is paid once and the pivot once per
other item. This cost depends on item weights, not on cyclic order.

Source: summation of the constructed script here. -/
theorem bill_star (w : α → ℕ) (a : α) (xs : List α) :
    bill w (star a xs) = (xs.map w).sum + xs.length*w a := by
  induction xs with
  | nil => simp [bill,star]
  | cons b l ih => simp [star,bill,Nat.add_mul] at ih ⊢; omega

/-- **Borrow a named helper outside the cycle.** Enter and leave via the local pivot;
only the helper is exchanged with the remaining cycle members in between.

Source: conjugated star construction here. -/
def borrow (z a : α) (xs : List α) : Script α := (z,a)::(star z xs ++ [(z,a)])

/-- **Borrowing has exactly the same net effect as the internal star**, and fixes the
helper in the net permutation. Nothing here requires the helper's own cycle to have
been sorted already.

Source: conjugation of Mathlib swaps proved here. -/
theorem product_borrow (z a : α) (xs : List α) (h : (a::xs).Nodup) (out : z ∉ a::xs) :
    product (borrow z a xs) = (a::xs).formPerm := by
  have aux (l : List α) (clean : ∀ t ∈ l, t ≠ z ∧ t ≠ a) :
      swap z a * product (l.map (fun t => (z,t))) =
        product (l.map (fun t => (a,t))) * swap z a := by
    induction l with
    | nil => simp [product]
    | cons b l ih =>
      have ne := clean b (.head _); specialize ih (fun t ht => clean t (.tail _ ht))
      change swap z a * (swap z b * product (l.map (fun t => (z,t)))) =
        (swap a b * product (l.map (fun t => (a,t)))) * swap z a
      rw [← mul_assoc,mul_swap_eq_swap_mul,swap_apply_left,swap_apply_of_ne_of_ne ne.1 ne.2,
        mul_assoc,ih,mul_assoc]
  have use := aux xs.reverse (by intro t ht; have m := List.mem_reverse.mp ht; exact
    ⟨fun eq => out (eq ▸ List.mem_cons_of_mem _ m),fun eq => h.notMem (eq ▸ m)⟩)
  change swap z a * product (star z xs) = product (star a xs) * swap z a at use
  change swap z a * product (star z xs ++ [(z,a)]) = _
  simp only [product,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]; rw [← mul_assoc]; change (_ * product _) * _ = _
  rw [use,mul_assoc,swap_mul_self,mul_one]; exact product_star a xs h

omit [DecidableEq α] in
/-- **Bill of borrowing a global pivot.** Both entry and restoration are charged.

Source: explicit script summation here. -/
theorem bill_borrow (w : α → ℕ) (z a : α) (xs : List α) :
    bill w (borrow z a xs) = (xs.map w).sum + 2*w a + (xs.length+2)*w z := by
  have h := bill_star w z xs; simp [borrow,bill,Nat.add_mul] at h ⊢; omega

end Cslib.Algorithms.Lean.ItemSwap
