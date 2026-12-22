/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Order intervals under adversarial replacements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22; §3.6, Problem 3.6(4), p. 76. Vadhan treats independent concentration
and asks how to amplify a frequency estimator. The exact robust order-interval event and its
finite-sample calculation are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CorruptionStableOrderIntervals
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Bracket a threshold by count requirements.** Require at least $l$ observations at or
below the threshold and at least $u$ at or above it. For ranks from $1$ through the sample size
these say respectively that the $l$th smallest observation is at most the threshold and the $u$th
largest is at least it. A rank of zero imposes no constraint, and a rank larger than the sample
size always fails. A tie at the threshold counts on both sides.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22; §3.6, Problem 3.6(4), p. 76. The textbook discusses majority error
reduction. The two-sided order interval, including ties, is local. -/
def Covers (x : I → ℝ) (t : ℝ) (l u : ℕ) := l ≤ #{i | x i ≤ t} ∧ u ≤ #{i | t ≤ x i}

omit [Fintype I] in
private lemma worst (T : Finset I) (b : ℕ) : ∃ D ⊆ T, D.card ≤ b ∧ (T \ D).card = T.card-b := by
  obtain ⟨D,sub,sz⟩ := T.exists_subset_card_eq (min_le_right b T.card)
  refine ⟨D,sub,sz.trans_le (min_le_left ..),?_⟩; rw [card_sdiff_of_subset sub,sz]; omega

omit [DecidableEq I] in
/-- **Sharp robust coverage after replacements.** On a finite real sample, an adversary
seeing every value may replace at most $b$ observations by arbitrary reals. Every resulting
sample has at least $l$ observations at or below the threshold $t$ and at least $u$ at or above
it exactly when the original number of observations at or below $t$, minus $b$ and truncated at
zero, is at least $l$, and the original number at or above $t$, minus $b$ and truncated at zero,
is at least $u$. Any natural numbers $b$, $l$, $u$ are allowed, and ties count on both sides.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22; §3.6, Problem 3.6(4), p. 76. The source bounds errors of independent
repetitions. The adversarial replacement equivalence is derived here. -/
theorem robust (x : I → ℝ) (t : ℝ) (b l u : ℕ) :
    (∀ y : I → ℝ, #{i | x i ≠ y i} ≤ b → Covers y t l u) ↔
      l ≤ #{i | x i ≤ t}-b ∧ u ≤ #{i | t ≤ x i}-b := by
  classical
  let L := univ.filter fun i ↦ x i ≤ t; let U := univ.filter fun i ↦ t ≤ x i
  have budget (D : Finset I) (z : ℝ) : #{i | x i ≠ (if i ∈ D then z else x i)} ≤ D.card := by
    apply card_le_card; intro i hi; by_contra n; simp [n] at hi
  constructor
  · intro h; obtain ⟨D,_,sz,eq⟩ := worst L b; obtain ⟨E,_,se,ee⟩ := worst U b
    have a := (h (fun i ↦ if i ∈ D then t+1 else x i) ((budget ..).trans sz)).1
    have c := (h (fun i ↦ if i ∈ E then t-1 else x i) ((budget ..).trans se)).2
    have dl : univ.filter (fun i ↦ (if i ∈ D then t+1 else x i) ≤ t) = L \ D := by
      ext i; by_cases e : i ∈ D <;> simp [e,L]
    have du : univ.filter (fun i ↦ t ≤ (if i ∈ E then t-1 else x i)) = U \ E := by
      ext i; by_cases e : i ∈ E <;> simp [e,U]
    rw [dl,eq] at a; rw [du,ee] at c; exact ⟨a,c⟩
  · rintro ⟨a,c⟩ y hy
    let D := univ.filter fun i ↦ x i ≠ y i
    have estimate (A B : Finset I) (sub : A \ D ⊆ B) : A.card-b ≤ B.card := by
      have bound := card_le_card sub; rw [card_sdiff] at bound
      have le := card_le_card (inter_subset_left (s₁ := D) (s₂ := A))
      change D.card ≤ b at hy; omega
    refine ⟨a.trans (estimate L _ ?_),c.trans (estimate U _ ?_)⟩ <;> intro i hi
    · obtain ⟨l,n⟩ := mem_sdiff.mp hi; have e : x i=y i := by simpa [D] using n
      simpa [L,← e] using l
    · obtain ⟨l,n⟩ := mem_sdiff.mp hi; have e : x i=y i := by simpa [D] using n
      simpa [U,← e] using l

omit [Fintype I] in
/-- **Exact independent-pattern mass with ties.** Let $S$ be a finite index set with $n$
elements, let $p$, $q$, $r$ be arbitrary real weights and $b$, $l$, $u$ natural numbers. A
labelled pattern is a set $A \subseteq S$ of indices strictly below the threshold together with
a set $C \subseteq S \setminus A$ of indices strictly above it; the other indices are ties.
Writing $a = |A|$ and $c = |C|$, the pattern is accepted when $l \le \max(0, n - c - b)$ and
$u \le \max(0, n - a - b)$, and then has weight $p^a q^c r^{n-a-c}$; otherwise its weight is
zero. The sum of the weights over all labelled patterns equals
$$\sum_{a=0}^{n} \binom{n}{a} \sum_{c=0}^{n-a} \binom{n-a}{c}\, w(a, c),$$
where $w(a, c) = p^a q^c r^{n-a-c}$ if $l \le \max(0, n - c - b)$ and
$u \le \max(0, n - a - b)$, and $w(a, c) = 0$ otherwise. When $p$, $q$, $r$ are nonnegative and
sum to one, this is the probability that $n$ independent observations, each strictly below,
strictly above or equal to the threshold with probabilities $p$, $q$, $r$, form an accepted
pattern. That probability reading is an interpretation; the statement itself is the identity
for arbitrary real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22; §3.6, Problem 3.6(4), p. 76. The book gives concentration for
bounded independent observations. The three-category enumeration for robust coverage is proved
here. -/
theorem law (S : Finset I) (p q r : ℝ) (b l u : ℕ) :
    let n := S.card
    let term := fun a c : ℕ ↦ if l ≤ n-c-b ∧ u ≤ n-a-b then p^a*q^c*r^(n-a-c) else 0
    (∑ A ∈ S.powerset, ∑ C ∈ (S \ A).powerset, term A.card C.card) =
      ∑ a ∈ range (n+1), (n.choose a : ℝ) *
        ∑ c ∈ range (n-a+1), ((n-a).choose c : ℝ)*term a c := by
  intro n term
  let G := fun a ↦ ∑ c ∈ range (n-a+1), ((n-a).choose c : ℝ)*term a c
  have inside (A : Finset I) (ha : A ∈ S.powerset) :
      (∑ C ∈ (S \ A).powerset, term A.card C.card) = G A.card := by
    rw [sum_powerset_apply_card (term A.card),card_sdiff_of_subset (mem_powerset.mp ha)]
    simp only [G,n,nsmul_eq_mul]
  rw [sum_congr rfl inside,sum_powerset_apply_card G]; simp only [G,n,nsmul_eq_mul]

end MathlibExt.Probability.CorruptionStableOrderIntervals
