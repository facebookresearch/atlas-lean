/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-!
# Lengths of swap factorizations within prescribed classes

Build a permutation by applying the factors of a word from right to left. Each transposition
either joins two cycles or splits one, and each split costs two extra factors in the final word.
Forbidding exchanges between different classes does not raise the minimum length for a
permutation that preserves each class.
-/

public section

open Equiv Equiv.Perm MetaMathlibExt

namespace ClassPreservingSwaps

variable {α : Type*} [Fintype α]

/-- **Counting splits in a permutation word.**
Start from the identity permutation of a finite set, and multiply on the left by each factor
in a list, reading from right to left. Count the steps at which the number of cycles increases,
including fixed points as cycles. For transpositions these are exactly the steps that split a
cycle into two.

Source: defined here. -/
@[expose] noncomputable def splitCount : List (Perm α) → ℕ
  | [] => 0
  | τ :: l => splitCount l + if cycleQuotientCount l.prod < cycleQuotientCount (τ * l.prod)
      then 1 else 0

variable [DecidableEq α]

/-- **Each split accounts for two extra transpositions.**
For a word of transpositions on an $n$-element set whose product has $c$ cycles including
fixed points, its length is $n-c+2s$, where $s$ counts the steps splitting a cycle when the
word is applied from right to left starting at the identity.

Source: proved here. -/
theorem length_balance (l : List (Perm α)) (h : ∀ τ ∈ l, IsSwap τ) :
    l.length = Fintype.card α - cycleQuotientCount l.prod + 2 * splitCount l := by
  induction l with
  | nil => simp [splitCount, cycleQuotientCount_one]
  | cons τ l ih =>
    have ht := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨a, b, hab, rfl⟩ := h τ List.mem_cons_self
    simp only [List.length_cons, List.prod_cons, splitCount]
    have hn := cycleQuotientCount_le_card (swap a b * l.prod)
    have hn' := cycleQuotientCount_le_card l.prod
    by_cases hs : l.prod.SameCycle a b
    · rw [cycleQuotientCount_swap_mul_of_sameCycle hab hs, ite_eq_left (Nat.lt_succ_self _)]
      rw [cycleQuotientCount_swap_mul_of_sameCycle hab hs] at hn; omega
    · have he := cycleQuotientCount_swap_mul_of_not_sameCycle hs
      rw [ite_eq_right (by omega)]; omega

private theorem confined (l : List (Perm α)) (h : ∀ τ ∈ l, IsSwap τ) (hz : splitCount l = 0) :
    ∀ τ ∈ l, SameCycle.setoid τ ≤ SameCycle.setoid l.prod := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    obtain ⟨a, b, hab, rfl⟩ := h τ List.mem_cons_self
    have hn : ¬ l.prod.SameCycle a b := by
      intro hs; simp [splitCount, cycleQuotientCount_swap_mul_of_sameCycle hab hs] at hz
    have hz' : splitCount l = 0 := (Nat.add_eq_zero_iff.mp hz).1
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) hz'
    intro t hm
    rw [List.prod_cons, sameCycle_setoid_swap_mul_of_not_sameCycle hn]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_sup_right
    · exact (ht t hm).trans le_sup_left

/-- **A minimum-length swap word never exchanges points of distinct final cycles.**
If a product of $n-c$ transpositions has $c$ cycles on $n$ points, fixed points included,
then every factor maps each point to another point of the same cycle of the final permutation.

Source: proved here. -/
theorem shortest_stays (l : List (Perm α)) (h : ∀ τ ∈ l, IsSwap τ)
    (hmin : l.length = Fintype.card α - cycleQuotientCount l.prod) :
    ∀ τ ∈ l, ∀ x, l.prod.SameCycle x (τ x) := by
  have hb := length_balance l h
  exact fun τ ht => sameCycle_setoid_le_iff.mp (confined l h (by omega) τ ht)

omit [Fintype α] in
private theorem swap_stays {r : Setoid α} {a b : α} (h : r a b) (x : α) : r x (swap a b x) := by
  by_cases ha : x = a
  · simpa [ha] using h
  by_cases hb : x = b
  · simpa [hb] using r.symm' h
  rw [swap_apply_of_ne_of_ne ha hb]

private theorem attain (r : Setoid α) (σ : Perm α) (hr : ∀ x, r x (σ x)) :
    ∃ l : List (Perm α), l.prod = σ ∧ l.length = Fintype.card α - cycleQuotientCount σ ∧
      ∀ τ ∈ l, ∃ a b, a ≠ b ∧ r a b ∧ τ = swap a b := by
  by_cases h : σ = 1
  · subst σ; exact ⟨[], by simp [cycleQuotientCount_one]⟩
  have hm : ∃ x, x ≠ σ x := by
    by_contra! hc; exact h (Perm.ext fun x => (hc x).symm)
  obtain ⟨x, hx⟩ := hm
  let τ := swap x (σ x)
  have he : cycleQuotientCount (τ * σ) = cycleQuotientCount σ + 1 :=
    cycleQuotientCount_swap_mul_of_sameCycle hx (sameCycle_apply_right.mpr (SameCycle.refl ..))
  have hn := cycleQuotientCount_le_card (τ * σ)
  have hlt : Fintype.card α - cycleQuotientCount (τ * σ) < Fintype.card α - cycleQuotientCount σ :=
    by omega
  obtain ⟨l, hp, hl, ha⟩ := attain r (τ * σ) (fun z => r.trans' (hr z) (swap_stays (hr x) (σ z)))
  refine ⟨τ :: l, by rw [List.prod_cons, hp]; exact swap_mul_self_mul .., by simp [hl]; omega, ?_⟩
  intro t ht; rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨x, σ x, hx, hr x, rfl⟩
  · exact ha t ht
termination_by Fintype.card α - cycleQuotientCount σ

omit [Fintype α] in
private theorem product_stays {r : Setoid α} (l : List (Perm α))
    (ha : ∀ τ ∈ l, ∃ a b, a ≠ b ∧ r a b ∧ τ = swap a b) : ∀ x, r x (l.prod x) := by
  induction l with
  | nil => exact fun x => r.refl' x
  | cons τ l ih =>
    obtain ⟨a, b, _, hab, rfl⟩ := ha τ List.mem_cons_self
    exact fun x => r.trans' (ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)) x)
      (swap_stays hab (l.prod x))

/-- **All transposition lengths under a partition constraint.**
Partition a finite $n$-element set into classes. A permutation $\sigma$ with $c$ cycles, counting
fixed points, is a product of exactly $m$ swaps within classes if and only if it preserves each
class and $m=n-c+2k$ for a nonnegative integer $k$ such that either $k=0$ or some class contains
two distinct points. If all classes are singletons, the empty word is the only possibility.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.7(a), p. 32, is the one-class existence case. The exact lengths under a partition constraint
are proved here. -/
theorem lengths_iff (r : Setoid α) (σ : Perm α) (m : ℕ) :
    (∃ l : List (Perm α), l.prod = σ ∧ l.length = m ∧
      ∀ τ ∈ l, ∃ a b, a ≠ b ∧ r a b ∧ τ = swap a b) ↔
    (∀ x, r x (σ x)) ∧ ∃ k : ℕ, m = Fintype.card α - cycleQuotientCount σ + 2 * k ∧
      (k = 0 ∨ ∃ a b, a ≠ b ∧ r a b) := by
  constructor
  · rintro ⟨l, rfl, rfl, h⟩
    refine ⟨product_stays l h, splitCount l, length_balance l (fun t ht => ?_), ?_⟩
    · obtain ⟨a, b, hab, _, rfl⟩ := h t ht; exact ⟨a, b, hab, rfl⟩
    · cases l with
      | nil => exact Or.inl rfl
      | cons t l =>
        obtain ⟨a, b, hab, hr, _⟩ := h t List.mem_cons_self
        exact Or.inr ⟨a, b, hab, hr⟩
  · rintro ⟨hr, k, rfl, hk⟩
    obtain ⟨l, hp, hl, ha⟩ := attain r σ hr
    rcases hk with rfl | ⟨a, b, hab, hr'⟩
    · exact ⟨l, hp, by simpa using hl, ha⟩
    · have hswap : ∃ x y, x ≠ y ∧ r x y ∧ swap a b = swap x y := ⟨a, b, hab, hr', rfl⟩
      induction k with
      | zero => exact ⟨l, hp, by simpa using hl, ha⟩
      | succ k ih =>
        obtain ⟨s, hs, hn, hall⟩ := ih
        refine ⟨swap a b :: swap a b :: s, by simp [hs, swap_mul_self_mul], by simp [hn]; omega, ?_⟩
        simpa only [List.forall_mem_cons] using And.intro hswap ⟨hswap, hall⟩

end ClassPreservingSwaps
