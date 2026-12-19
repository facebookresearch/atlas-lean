/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Equal credit wallets for coordinated quadratic votes -/

@[expose] public section
namespace MathlibExt.GameTheory.QuadraticVoiceWallet
open Finset

/-- **Implementation of integer voice targets.** There are $n$ voters and $m$ issues.
On issue $j$ the group needs exactly $T_j$ affirmative votes. A voter assigning $x$
votes to an issue spends $x^2$ credits there. Wallet credits are pooled across issues
for each person but cannot move between people. Unused credits are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, discusses coordinated
allocation of votes. The individual quadratic wallet constraints are defined here. -/
def Funds (n m : ℕ) (T : ℕ → ℕ) (K : ℕ) (x : ℕ → ℕ → ℕ) :=
  (∀ j < m, (∑ i ∈ range n, x i j)=T j) ∧ ∀ i < n, (∑ j ∈ range m, (x i j) ^ 2) ≤ K

private theorem rotations (n : ℕ) (pos : 0 < n) (t : ℕ) : (∑ i ∈ range n, (t + i) / n)=t := by
  induction t with
  | zero => apply sum_eq_zero; intro i hi; simpa using Nat.div_eq_of_lt (mem_range.mp hi)
  | succ t ih =>
    let f := fun i => (t + i) / n
    have eq := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
    have e : f n=f 0 + 1 := by simpa [f] using Nat.add_div_right t pos
    rw [e] at eq; change (∑ i ∈ range n, f i)=t at ih; rw [ih] at eq
    have form i : (t + 1 + i) / n=f (i + 1) := by dsimp [f]; congr 1; omega
    simp_rw [form]; omega

private theorem supportLine (q x : ℕ) : (2 * q + 1) * x ≤ x ^ 2 + q * (q + 1) := by
  suffices h : (2 * (q:ℤ) + 1) * x ≤ (x:ℤ) ^ 2 + q * ((q:ℤ) + 1) by exact_mod_cast h
  rcases le_or_gt x q with l|l
  · have v : (x:ℤ) ≤ q := by exact_mod_cast l
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (by omega : 0 ≤ (q:ℤ) + 1 - x)]
  · have v : (q:ℤ) + 1 ≤ x := by exact_mod_cast l
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (by omega : 0 ≤ (x:ℤ) - q)]

/-- **Smallest common ballot budget for targets in one band.** Suppose the target on
issue $j$ is $nq+r_j$ with $0≤r_j≤n$, with the same $q$ on every issue and $n>0$ voters.
Let $R$ be the sum of the remainders. The least per-person wallet is
$m q^2+(2q+1)\lceil R/n\rceil$. It is attained with only $q$ and $q+1$ votes on each
issue, spreading the extra votes cyclically across voters from issue to issue. No more
uneven individual ballot, even one going below $q$ on some issues, can lower this wallet.
An empty issue set and exact multiples of $n$ are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, treats cumulative voting.
The exact quadratic wallet and simultaneous rounding construction are proved here. -/
theorem cap (n m q : ℕ) (nPos : 0 < n) (r : ℕ → ℕ) (bound : ∀ j < m, r j ≤ n) :
    let T := fun j => n * q + r j; let P := fun k => ∑ j ∈ range k, r j
    let level := fun i j => (P j + i) / n
    let x := fun i j => q + (level i (j + 1) - level i j)
    let K := m * q ^ 2 + (2 * q + 1) * ((P m + (n - 1)) / n)
    Funds n m T K x ∧ ∀ k, (∃ b, Funds n m T k b) ↔ K ≤ k := by
  intro T P level x K
  have step j : P (j + 1)=P j + r j := sum_range_succ ..
  have mono i j : level i j ≤ level i (j + 1) := by
    apply Nat.div_le_div_right; rw [step]; omega
  have inc i j (hj : j < m) : level i (j + 1) ≤ level i j + 1 := by
    dsimp [level]; rw [← Nat.add_div_right _ nPos]
    apply Nat.div_le_div_right; rw [step]; have := bound j hj; omega
  let extra := fun i j => level i (j + 1) - level i j
  have plus i j : extra i j + level i j=level i (j + 1) := Nat.sub_add_cancel (mono i j)
  have row i (hi : i < n) : (∑ j ∈ range m, extra i j)=level i m := by
    have cumulative k : (∑ j ∈ range k, extra i j)=level i k := by
      induction k with
      | zero => simp [level, P, Nat.div_eq_of_lt hi]
      | succ k ih => rw [sum_range_succ, ih]; linarith only [plus i k]
    exact cumulative m
  have col j : (∑ i ∈ range n, extra i j)=r j := by
    have e := sum_congr (s₁ := range n) rfl (fun i _ => plus i j)
    rw [sum_add_distrib] at e; dsimp only [level] at e
    rw [rotations n nPos, rotations n nPos, step] at e; omega
  have works : Funds n m T K x := by
    constructor
    · intro j _; change (∑ i ∈ range n, (q + extra i j))=_; rw [sum_add_distrib, col]; simp [T]
    · intro i hi; have line j (hj : j ∈ range m) : (x i j) ^ 2=q ^ 2 + (2 * q + 1) * extra i j := by
        have z := inc i j (mem_range.mp hj)
        have f : extra i j ≤ 1 := by dsimp [extra]; omega
        change (q + extra i j) ^ 2=_; interval_cases h : extra i j <;> ring
      rw [sum_congr rfl line, sum_add_distrib,← mul_sum, row i hi]
      simp only [sum_const, card_range, nsmul_eq_mul]
      have v := Nat.div_le_div_right (c := n) (show P m + i ≤ P m + (n - 1) by omega)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ v) _
  refine ⟨works, ?_⟩; intro k; constructor
  · rintro ⟨b, tot, paid⟩
    let votes := fun i => ∑ j ∈ range m, b i j
    obtain ⟨i, mi, large⟩ := exists_max_image (range n) votes ⟨0, mem_range.mpr nPos⟩
    have agg : (∑ h ∈ range n, votes h)=m * (n * q) + P m := by
      dsimp [votes]; rw [sum_comm, sum_congr rfl (fun j hj => tot j (mem_range.mp hj))]
      dsimp [T, P]; rw [sum_add_distrib]; simp
    have tall := sum_le_card_nsmul (range n) votes (votes i) large
    rw [agg, card_range, nsmul_eq_mul] at tall
    have lower : (P m + (n - 1)) / n + m * q ≤ votes i := by
      rw [← Nat.add_mul_div_left _ _ nPos]; apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul nPos).2; nlinarith only [tall, show n - 1 < n by omega]
    have s := sum_le_sum (s := range m) (fun j _ => supportLine q (b i j))
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s
    change (2 * q + 1) * votes i ≤ _ at s
    dsimp [K]; nlinarith only [s, paid i (mem_range.mp mi), Nat.mul_le_mul_left (2 * q + 1) lower]
  · intro enough; exact ⟨x, works.1, fun i hi => (works.2 i hi).trans enough⟩

end MathlibExt.GameTheory.QuadraticVoiceWallet
