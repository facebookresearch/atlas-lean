/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Recovering indispensable pack sizes from minimum shopping bills -/

@[expose] public section
namespace MathlibExt.GameTheory.IrreduciblePackMenu

/-- **Attainable bills for a buyer who needs an exact integer quantity.** A finite
menu lists positive pack sizes, with a nonnegative integer quote per pack. A cart is
any finite list of listed sizes, allowing repeated purchases and an empty cart. It
must sum to the exact requested quantity $n$; surplus units cannot be discarded. Add
all pack quotes without an order fee. A bill is attainable only by a legal whole cart.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparing
feasible actions. The order constraint and repeatable quantity packs are defined here. -/
def bills (M : Finset ℕ) (v : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {b | ∃ xs : List ℕ, (∀ i ∈ xs, i ∈ M) ∧ xs.sum=n ∧ (xs.map v).sum=b}

/-- **Only strictly cheaper unsplittable orders require a matching posted pack.** Fix
any finite observation horizon $N$, including zero, and a table $P$ of nonnegative
integer bills through $N$, with the empty order free. Assume the tabulated bill for a
sum is at most the two component bills whenever the sum is in range. On any finite
menu of positive sizes at most $N$, the cheapest attainable bill is exactly $P$ at
every observed demand if and only if no listed pack undercuts its own tabulated bill
and every positive size strictly cheaper than *every* nontrivial split is listed at
exactly that bill. Thus precisely these sizes are indispensable; all other packs may
be suppressed together. Quotes on sizes outside the menu are immaterial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The inverse description of all compatible pack menus is derived here. -/
theorem menus (N : ℕ) (P v : ℕ → ℕ) (M : Finset ℕ) (empty : P 0 = 0)
    (sub : ∀ a b, a + b ≤ N → P (a + b) ≤ P a + P b) (sizes : ∀ i ∈ M, 0 < i ∧ i ≤ N) :
    (∀ n≤N, IsLeast (bills M v n) (P n)) ↔ (∀ i ∈ M, P i≤v i) ∧
      ∀ n, n ∈ Finset.Icc 1 N → (∀ i, 0 < i → i < n → P n<P i + P (n - i)) → n ∈ M ∧ v n=P n := by
  classical
  constructor
  · intro fits
    have singleton i (hi : i ∈ M) : P i≤v i := (fits _ (sizes _ hi).2).2
      ⟨[i], by simpa using hi, by simp, by simp⟩
    refine ⟨singleton, ?_⟩; intro n lim strict; obtain ⟨pos, nN⟩ := Finset.mem_Icc.mp lim
    obtain ⟨xs, valid, qty, price⟩ := (fits n nN).1
    cases xs with
    | nil => simp at qty; omega
    | cons i tail =>
      have hi := valid i (by simp); have pi := (sizes i hi).1
      simp only [List.sum_cons, List.map_cons] at qty price
      cases tail with
      | nil =>
        simp only [List.sum_nil, List.map_nil, Nat.add_zero] at qty price
        subst n; exact ⟨hi, price⟩
      | cons j rest =>
        have hj := valid j (by simp); have pj := (sizes j hj).1
        have eq : n - i=(j::rest).sum := by omega
        have low := (fits (j::rest).sum (by omega)).2 (show ((j::rest).map v).sum ∈
            bills M v (j::rest).sum from
            ⟨_, fun t ht => valid t (List.mem_cons_of_mem _ ht), rfl, rfl⟩)
        have more : 0<(j::rest).sum := by simp only [List.sum_cons]; omega
        have gap := strict i pi (by omega); rw [eq] at gap; have z := singleton i hi; omega
  · rintro ⟨priced, forced⟩
    have lower (xs : List ℕ) (valid : ∀ i ∈ xs, i ∈ M) (bound : xs.sum≤N) :
        P xs.sum≤(xs.map v).sum := by
      induction xs with
      | nil => simp [empty]
      | cons i tail ih =>
        simp only [List.sum_cons, List.map_cons] at bound ⊢
        exact (sub _ _ bound).trans (Nat.add_le_add (priced i (valid i (by simp)))
          (ih (fun j hj => valid j (List.mem_cons_of_mem _ hj)) (by omega)))
    have att n (bound : n≤N) : P n ∈ bills M v n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases z : n=0
        · subst n; exact ⟨[], by simp, rfl, by simp [empty]⟩
        by_cases atom : ∀ i, 0 < i → i < n → P n<P i + P (n - i)
        · obtain ⟨m, eq⟩ := forced n (Finset.mem_Icc.mpr ⟨by omega, bound⟩) atom
          exact ⟨[n], by simpa using m, by simp, by simp [eq]⟩
        · push Not at atom; obtain ⟨i, pi, lt, cheap⟩ := atom
          have low := sub i (n - i) (by omega); have e : i + (n - i)=n := by omega
          rw [e] at low; obtain ⟨as, ma, qa, pa⟩ := ih i lt (by omega)
          obtain ⟨bs, mb, qb, pb⟩ := ih (n - i) (by omega) (by omega)
          refine ⟨as++bs, ?_, ?_, ?_⟩
          · intro t ht; exact (List.mem_append.mp ht).elim (ma t) (mb t)
          · rw [List.sum_append, qa, qb, e]
          · rw [List.map_append, List.sum_append, pa, pb]; omega
    intro n hn; refine ⟨att n hn, ?_⟩; rintro b ⟨xs, ok, rfl, rfl⟩; exact lower xs ok hn

end MathlibExt.GameTheory.IrreduciblePackMenu
