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
below the threshold and at least $u$ at or above it. For positive ranks these are respectively
the $l$th smallest and $u$th largest observations. A tie at the threshold counts on both sides.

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
interval covers the threshold exactly when each original one-sided count, reduced by $b$
with truncation at zero, meets its rank requirement. The extremal modifications on the two
sides need not be the same. Zero rank requirements and ties are permitted.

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
/-- **Exact independent-pattern mass with ties.** Let each observation fall strictly below,
strictly above, or exactly on the target with probabilities $p,q,r$. Enumerate the below set
and a disjoint above set; all remaining indices are ties. For the indicated finite sample,
the mass of robust patterns is the displayed double binomial sum. For a probability reading
the three weights are nonnegative and sum to one; the polynomial identity itself does not
need normalization. Unlike a union bound, this counts each accepted pattern exactly once.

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
