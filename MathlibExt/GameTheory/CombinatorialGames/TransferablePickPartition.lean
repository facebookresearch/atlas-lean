/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Pricing the initial choice right in a take-or-give draft -/

@[expose] public section
namespace MathlibExt.GameTheory.TransferablePickPartition

/-- **Priority margin of a coupon list.** For a list of nonnegative integer face values,
`margin [] = 0`, and `margin (z :: L)` is the absolute difference between $z$ and `margin L`;
both truncated subtractions are $\max(u-v,0)$ in the indicated argument order.

Read as a draft in which coupons arrive in their listed order, taking the next coupon gives the
other player the next choice, giving it away keeps that choice, and both players maximize their
own totals, `margin` is the optimal margin of the player holding the next choice; the module proves
statements about this recursion, not this game value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares continuation
payoffs. The transferable priority convention is specified here. -/
def margin : List ℕ → ℕ
  | [] => 0
  | z::L => z - margin L + (margin L - z)

/-- **Orderings attain the best unrestricted two-basket discrepancy.** For any finite book of
nonnegative coupons and any tolerance $t$, some ordering $Q$ of the book has `margin Q ≤ t`
exactly when a partition into two baskets has face sums differing by at most $t$. In particular
some ordering has margin zero precisely when the whole book can be divided equally. With faces
one, two and three, an equal division does not give margin zero for every ordering: the orders
$(1,2,3)$ and $(2,1,3)$ have margin zero and the order $(3,2,1)$ has margin two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, supplies backward
comparison. The equivalence with unrestricted partitions is derived here. -/
theorem agendas (book : List ℕ) : let gap := fun a b : ℕ => a - b + (b - a)
    (∀ t : ℕ, (∃ Q : List ℕ, Q.Perm book ∧ margin Q≤t) ↔
      ∃ A B : List ℕ, (A++B).Perm book ∧ gap A.sum B.sum≤t) ∧
      ((∃ Q : List ℕ, Q.Perm book ∧ margin Q=0) ↔
        ∃ A B : List ℕ, (A++B).Perm book ∧ A.sum=B.sum) ∧
      margin [1, 2, 3]=0 ∧ margin [2, 1, 3]=0 ∧ margin [3, 2, 1]=2 := by
  intro gap
  have place (x y z : ℕ) (h : x≤y) : gap z (gap x y)=gap (x + z) y := by dsimp [gap]; omega
  have sym (x y : ℕ) : gap x y=gap y x := by dsimp [gap]; omega
  have left (z : ℕ) (A B : List ℕ) : ((z::A)++B).Perm (z::(A++B)) := .refl _
  have right (z : ℕ) (A B : List ℕ) : (A++z::B).Perm (z::(A++B)) := List.perm_middle
  have realize (Q : List ℕ) : ∃ A B : List ℕ, (A++B).Perm Q ∧ margin Q=gap A.sum B.sum := by
    induction Q with
    | nil => exact ⟨[],[],.refl _, rfl⟩
    | cons z Q ih =>
      obtain ⟨A, B, perm, eq⟩ := ih; change ∃ A B : List ℕ, _ ∧ gap z (margin Q)=_
      rw [eq]; rcases le_total A.sum B.sum with h | h
      · exact ⟨z::A, B, (left ..).trans (perm.cons z), by simpa [Nat.add_comm] using place _ _ z h⟩
      · refine ⟨A, z::B, (right ..).trans (perm.cons z), ?_⟩
        rw [sym A.sum B.sum, place _ _ _ h, sym]; simp [Nat.add_comm]
  have fin (A L : List ℕ) : margin (A++L)≤A.sum + margin L := by
    induction A with
    | nil => simp
    | cons z A ih => simp only [List.cons_append, margin, List.sum_cons]; omega
  have build (A B : List ℕ) (x y : ℕ) (tail : List ℕ) (eq : margin tail=gap x y) :
      ∃ Q : List ℕ, Q.Perm (A++B++tail) ∧ margin Q≤gap (x + A.sum) (y + B.sum) := by
    induction A generalizing B x y tail with
    | nil =>
      induction B generalizing x y tail with
      | nil => exact ⟨tail, by simp, by simp [eq]⟩
      | cons z B ih =>
        by_cases h : y≤x
        · have e : margin (z::tail)=gap x (y + z) := by
            change gap z (margin tail)=_; rw [eq, sym x y, place _ _ _ h, sym]
          obtain ⟨Q, perm, v⟩ := ih x (y + z) (z::tail) e
          refine ⟨Q, ?_, ?_⟩
          · simpa using perm.trans (right z B tail)
          · simpa [Nat.add_assoc] using v
        · refine ⟨(z::B)++tail, by simp, ?_⟩; have v := fin (z::B) tail
          simp only [List.sum_nil, List.sum_cons, Nat.add_zero] at *; dsimp [gap] at *; omega
    | cons z A ih =>
      induction B generalizing x y tail with
      | nil =>
        rcases le_total x y with h | h
        · have e : margin (z::tail)=gap (x + z) y := by change gap z _=_; rw [eq, place _ _ _ h]
          obtain ⟨Q, perm, v⟩ := ih [] (x + z) y (z::tail) e
          refine ⟨Q, ?_, ?_⟩
          · simpa using (show Q.Perm (A++z::tail) by simpa using perm).trans (right z A tail)
          · simpa [Nat.add_assoc] using v
        · refine ⟨(z::A)++tail, by simp, ?_⟩; have v := fin (z::A) tail
          simp only [List.sum_nil, List.sum_cons, Nat.add_zero] at *; dsimp [gap] at *; omega
      | cons w B ib =>
        rcases le_total x y with h | h
        · have e : margin (z::tail)=gap (x + z) y := by change gap z _=_; rw [eq, place _ _ _ h]
          obtain ⟨Q, perm, v⟩ := ih (w::B) (x + z) y (z::tail) e
          exact ⟨Q, perm.trans (right z (A++w::B) tail), by simpa [Nat.add_assoc] using v⟩
        · have e : margin (w::tail)=gap x (y + w) := by
            change gap w _=_; rw [eq, sym x y, place _ _ _ h, sym]
          obtain ⟨Q, perm, v⟩ := ib x (y + w) (w::tail) e
          have perm' := ((right w B tail).trans (List.Perm.refl _)).append_left (z::A)
          exact ⟨Q, perm.trans (by simpa [List.append_assoc] using perm'),
            by simpa [Nat.add_assoc] using v⟩
  have iff t : (∃ Q : List ℕ, Q.Perm book ∧ margin Q≤t) ↔
      ∃ A B : List ℕ, (A++B).Perm book ∧ gap A.sum B.sum≤t := by
    constructor
    · rintro ⟨Q, p, h⟩; obtain ⟨A, B, q, e⟩ := realize Q; exact ⟨A, B, q.trans p, e ▸ h⟩
    · rintro ⟨A, B, p, h⟩; obtain ⟨Q, q, v⟩ := build A B 0 0 [] rfl
      exact ⟨Q, (by simpa using q : Q.Perm (A++B)).trans p, (by simpa using v : margin Q≤_).trans h⟩
  refine ⟨iff, ?_, by decide⟩; constructor
  · rintro ⟨Q, p, zero⟩; obtain ⟨A, B, perm, d⟩ := (iff 0).1 ⟨Q, p, zero.le⟩
    exact ⟨A, B, perm, by dsimp [gap] at d; omega⟩
  · rintro ⟨A, B, perm, bal⟩
    have zero : gap A.sum B.sum≤0 := by dsimp [gap]; rw [bal]; simp
    obtain ⟨Q, p, lo⟩ := (iff 0).2 ⟨A, B, perm, zero⟩; exact ⟨Q, p, by omega⟩

end MathlibExt.GameTheory.TransferablePickPartition
