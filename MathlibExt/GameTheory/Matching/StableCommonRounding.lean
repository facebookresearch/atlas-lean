/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Integer decomposition of stable assignment payoffs -/

@[expose] public section
namespace MathlibExt.GameTheory.StableCommonRounding

open Finset

private theorem grid_sum (q : ℕ) (hq : 0 < q) (x : ℕ) : (∑ t ∈ range q, (x + t) / q) = x := by
  induction x with
  | zero => apply sum_eq_zero; intro t ht; simpa using Nat.div_eq_of_lt (mem_range.mp ht)
  | succ x ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have e := sum_range_succ' (fun t => (x + t) / (k + 1)) k
    have f := sum_range_succ (fun t => (x + 1 + t) / (k + 1)) k
    have same : (fun t : ℕ => (x + (t + 1)) / (k + 1)) = fun t => (x + 1 + t) / (k + 1) := by
      funext t; congr 1; omega
    change (∑ t ∈ range (k + 1), (x + t) / (k + 1)) =
      (∑ t ∈ range k, (fun t : ℕ => (x + (t + 1)) / (k + 1)) t) + (x + 0) / (k + 1) at e
    rw [same] at e; simp only [Nat.add_zero] at e; rw [ih] at e
    rw [show x + 1 + k=x + (k + 1) by omega, Nat.add_div_right _ hq] at f
    change (∑ t ∈ range (k + 1), (x + 1 + t) / (k + 1)) = x + 1
    rw [f,← Nat.add_assoc]; exact congrArg (fun z : ℕ => z + 1) e.symm

private theorem paired (q x y v t : ℕ) (hq : 0 < q) (ht : t < q) :
    let a := x + (q - 1 - t); let b := y + t
    (q * v ≤ x + y → v ≤ a / q + b / q) ∧ (q * v=x + y → v=a / q + b / q) := by
  intro a b; have total : a + b + 1=x + y + q := by dsimp [a, b]; omega
  have ea := Nat.mod_add_div a q; have eb := Nat.mod_add_div b q
  have ra := Nat.mod_lt a hq; have rb := Nat.mod_lt b hq
  have lower (h : q * v ≤ x + y) : v ≤ a / q + b / q := by
    by_contra! bad; have m := Nat.mul_le_mul_left q (show a / q + b / q + 1 ≤ v by omega)
    simp only [Nat.mul_add, Nat.mul_one] at m; omega
  refine ⟨lower, ?_⟩; intro eq; apply le_antisymm (lower eq.le); by_contra! bad
  have m := Nat.mul_le_mul_left q (show v + 1 ≤ a / q + b / q by omega)
  simp only [Nat.mul_add, Nat.mul_one] at m; omega

/-- **Synchronized integer payoff splits.** Buyers and sellers are indexed so that buyer $i$
is paired with seller $i$. Pair values $V_{ij}$ are nonnegative integers. Write the stable
nonnegative payoffs as $u_i/q,p_j/q$, for an integer $q>0$: each matched pair exhausts its
value and every other pair is covered. For each integer $0≤t<q$ the seller rounds to
$\lfloor(p_j+t)/q\rfloor$ and the buyer to $\lfloor(u_i+q-1-t)/q\rfloor$. The resulting
integer payoffs are stable for the same matching, simultaneously on all pairs. Each rounded
entry is between the floor and ceiling of its original value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.5.1, p. 306, specifies stable
assignment payoffs. The common rounding theorem is proved here. -/
theorem stable {I : Type*} (q : ℕ) (hq : 0 < q) (V : I → I → ℕ) (u p : I → ℕ)
    (cover : ∀ i j, q * V i j ≤ u i + p j) (tight : ∀ i, q * V i i = u i + p i)
    (t : ℕ) (ht : t < q) :
    let U := fun i => (u i + (q - 1 - t)) / q; let P := fun j => (p j + t) / q
    (∀ i j, V i j ≤ U i + P j) ∧ (∀ i, V i i = U i + P i) ∧
      (∀ i, U i ∈ Set.Icc (u i / q) ((u i + (q - 1)) / q)) ∧
      (∀ j, P j ∈ Set.Icc (p j / q) ((p j + (q - 1)) / q)) := by
  intro U P
  refine ⟨fun i j => (paired q (u i) (p j) (V i j) t hq ht).1 (cover i j),
    fun i => (paired q (u i) (p i) (V i i) t hq ht).2 (tight i), ?_, ?_⟩
  · intro i; constructor <;> apply Nat.div_le_div_right <;> omega
  · intro j; constructor <;> apply Nat.div_le_div_right <;> omega

/-- **Exact decomposition at the original denominator.** For nonnegative integer pair values,
a fixed perfect matching and stable payoffs on a $1/q$ grid with $q>0$, there are exactly
$q$ terms in an equal-weight decomposition into stable integral payoff vectors for that
matching. Terms may repeat. The sums of the integral buyer and seller payoffs at each label
are the original numerators, so no finer denominator or change of matching is necessary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.5.1 and Proposition 17.5.2,
p. 306, describe stability and minimum covers. The grid decomposition is proved here. -/
theorem decompose {I : Type*} (q : ℕ) (hq : 0 < q) (V : I → I → ℕ) (u p : I → ℕ)
    (cover : ∀ i j, q * V i j ≤ u i + p j) (tight : ∀ i, q * V i i = u i + p i) :
    ∃ U P : ℕ → I → ℕ, (∀ t < q, (∀ i j, V i j ≤ U t i + P t j) ∧ (∀ i, V i i = U t i + P t i)) ∧
      (∀ i, (∑ t ∈ range q, U t i) = u i) ∧ ∀ j, (∑ t ∈ range q, P t j) = p j := by
  refine ⟨fun t i => (u i + (q - 1 - t)) / q, fun t j => (p j + t) / q, ?_, ?_, ?_⟩
  · intro t ht; have h := stable q hq V u p cover tight t ht; exact ⟨h.1, h.2.1⟩
  · intro i; rw [sum_range_reflect (fun t => (u i + t) / q), grid_sum q hq]
  · exact fun j => grid_sum q hq (p j)

end MathlibExt.GameTheory.StableCommonRounding
