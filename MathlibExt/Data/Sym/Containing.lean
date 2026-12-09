/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Multiset.AddSub

/-!
# Symmetric words containing a fixed multiset

For a type `α`, a multiset `t`, and `k : ℕ`, removing `t` gives a bijection from
length-`k+|t|` symmetric words containing `t` to length-`k` symmetric words. The inverse adds
`t`.

For alphabet `Fin(n+1)` and `|t| ≤ m`, the number of length-`m` symmetric words containing `t`
is `Nat.choose (n+m-|t|) n`, with no restriction on `n`. If `m < |t|`, the containing-word
set is empty. The binomial formula also gives zero in this case when `|t| ≤ n`.

Reference for the multiset coefficient: Stanley, *Enumerative Combinatorics*, Volume 1,
second edition, §1.2.
-/

@[expose] public section
noncomputable section

namespace Sym

universe u

variable {α : Type u}

/-- For a type `α`, a multiset `t : Multiset α`, and `k : ℕ`, there is an equivalence `{s : Sym α
(k+t.card) // t ≤ s.val} ≃ Sym α k`. It sends `s` to the multiset difference `s.val - t`, and
its inverse sends `u` to `u.val + t`. -/
def containingFixedEquiv (t : Multiset α) (k : ℕ) :
    {s : Sym α (k + t.card) // t ≤ s.val} ≃ Sym α k := by
  classical
  exact
    { toFun := fun s => ⟨s.val.val - t, by
        rw [Multiset.card_sub s.property, s.val.property]
        omega⟩
      invFun := fun s =>
        ⟨⟨s.val + t, by rw [Multiset.card_add, s.property]⟩, Multiset.le_add_left t s.val⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        exact Multiset.sub_add_cancel s.property
      right_inv := fun s => by
        apply Subtype.ext
        exact Multiset.add_sub_cancel_right }

/-- For every `n,m : ℕ` and `t : Multiset (Fin(n+1))` with `t.card ≤ m`, the number of
length-`m` symmetric words containing `t` is `Nat.choose (n+m-t.card) n`. Repeated elements
of `t` impose no bound on the alphabet size. -/
theorem card_containing_fixed_fin_of_card_le (n m : ℕ) (t : Multiset (Fin (n + 1)))
    (ht : t.card ≤ m) :
    Fintype.card {s : Sym (Fin (n + 1)) m // t ≤ s.val} = (n + m - t.card).choose n := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + t.card :=
    ⟨m - t.card, (Nat.sub_add_cancel ht).symm⟩
  subst m
  rw [Fintype.card_congr (containingFixedEquiv t k), Sym.card_sym_eq_choose, Fintype.card_fin]
  have hleft : n + 1 + k - 1 = n + k := by omega
  have hright : n + (k + t.card) - t.card = n + k := by omega
  rw [hleft, hright]
  exact (Nat.choose_symm_add (a := n) (b := k)).symm

/-- If `m < t.card`, there is no length-`m` symmetric word over `Fin(n+1)` containing `t`.
This zero count holds for every alphabet size, including `n = 0`. -/
theorem card_containing_fixed_fin_eq_zero (n m : ℕ) (t : Multiset (Fin (n + 1)))
    (ht : m < t.card) :
    Fintype.card {s : Sym (Fin (n + 1)) m // t ≤ s.val} = 0 := by
  classical
  let : IsEmpty {s : Sym (Fin (n + 1)) m // t ≤ s.val} :=
    ⟨fun s => (not_le_of_gt ht) (by
      have h := Multiset.card_le_card s.property
      simpa only [s.val.property] using h)⟩
  exact Fintype.card_of_isEmpty

/-- Let `n,m : ℕ` and `t : Multiset (Fin(n+1))` satisfy `t.card ≤ n`. Then the set of length-`m`
symmetric words containing `t` has cardinality `Nat.choose (n+m-t.card) n`, including the
zero count when `m < t.card`. For the general case `t.card ≤ m`, use
`card_containing_fixed_fin_of_card_le`. -/
theorem card_containing_fixed_fin (n m : ℕ) (t : Multiset (Fin (n + 1))) (ht : t.card ≤ n) :
    Fintype.card {s : Sym (Fin (n + 1)) m // t ≤ s.val} = (n + m - t.card).choose n := by
  by_cases hm : t.card ≤ m
  · exact card_containing_fixed_fin_of_card_le n m t hm
  · rw [card_containing_fixed_fin_eq_zero n m t (Nat.lt_of_not_ge hm),
      Nat.choose_eq_zero_of_lt (by omega : n + m - t.card < n)]

end Sym
