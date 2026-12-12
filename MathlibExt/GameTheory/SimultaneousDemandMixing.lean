/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A fully mixed law in simultaneous integer bargaining -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SimultaneousDemandMixing
open Finset

/-- **Best response in the simultaneous demand game.** With $n>0$, action $i$ for
$0≤i<n$ requests $i+1$ units. A player receives that quantity if the two requests total
at most $n+1$, and receives zero otherwise. The payoff of asking for $i+1$ against a law
$q$ is therefore $(i+1)$ times its first $n-i$ masses. A mixed law is a best response
when no pure demand improves on its mean payoff. Only the first $n$ entries of a law count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, discusses bargaining
over a fixed division. The simultaneous integer-demand game is defined here. -/
def Best (n : ℕ) (p q : ℕ → ℝ) :=
  let pay := fun i : ℕ => ((i : ℝ) + 1) * (∑ j ∈ range (n - i), q j)
  ∀ i < n, pay i ≤ ∑ j ∈ range n, p j * pay j

/-- **Unique full-support equilibrium of integer demand bargaining.** If both laws put
positive probability on every admissible demand $1,\ldots,n$, they are mutual best replies
exactly when both have cumulative probability $1/(n+1-k)$ on demands at most $k$, for
$1≤k≤n$. The cumulative probability at zero is zero. The consecutive differences are
positive and sum to one, so the equilibrium exists, and every pure demand pays one in
expectation against it. No uniqueness is asserted for equilibria with missing demands.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, supplies a fixed-surplus
agreement setting. The full-mixing demand law is proved here. -/
theorem uniqueMix (n : ℕ) (hn : 0 < n) :
    let F := fun k : ℕ => if k=0 then (0 : ℝ) else 1 / ((n + 1 - k : ℕ) : ℝ)
    let d := fun i => F (i + 1) - F i
    let law := fun x : ℕ → ℝ => (∀ i < n, 0 < x i) ∧ (∑ i ∈ range n, x i)=1
    law d ∧ (∀ i < n, ((i : ℝ) + 1) * (∑ j ∈ range (n - i), d j)=1) ∧
      ∀ p q, law p → law q → ((Best n p q ∧ Best n q p) ↔ ∀ i < n, p i=d i ∧ q i=d i) := by
  intro F d law
  have cum k : (∑ i ∈ range k, d i)=F k := by
    dsimp [d]; rw [sum_range_sub]; simp [F]
  have dn : law d := by
    refine ⟨?_, by rw [cum]; simp [F, hn.ne']⟩; intro i hi
    by_cases z : i=0
    · subst i; dsimp [d, F]; simp only [one_div, sub_zero, inv_pos, Nat.cast_pos]; omega
    · dsimp [d, F]; simp only [ite_false, z]
      have less : (n + 1 - (i + 1) : ℕ) < n + 1 - i := by omega
      have nz : (0 : ℝ) < (n + 1 - (i + 1) : ℕ) := by
        exact_mod_cast (show 0 < n + 1 - (i + 1) by omega)
      exact sub_pos.mpr (one_div_lt_one_div_of_lt nz (by exact_mod_cast less))
  have pays i (hi : i < n) : ((i : ℝ) + 1) * (∑ j ∈ range (n - i), d j)=1 := by
    rw [cum]; dsimp [F]; simp only [show n - i ≠ 0 by omega, ite_false]
    rw [show n + 1 - (n - i)=i + 1 by omega]
    push_cast; field_simp
  have oneSide (p q : ℕ → ℝ) (lp : law p) (lq : law q) : Best n p q ↔ ∀ i < n, q i=d i := by
    let pay := fun i : ℕ => ((i : ℝ) + 1) * (∑ j ∈ range (n - i), q j)
    let mean := ∑ j ∈ range n, p j * pay j
    constructor
    · intro best
      have bound i (mem : i ∈ range n) : p i * pay i ≤ p i * mean :=
        mul_le_mul_of_nonneg_left (best i (mem_range.mp mem)) (lp.1 i (mem_range.mp mem)).le
      have same : (∑ i ∈ range n, p i * pay i)=∑ i ∈ range n, p i * mean := by
        rw [← sum_mul, lp.2, one_mul]
      have eq i (hi : i < n) : pay i=mean := by
        have h := (sum_eq_sum_iff_of_le bound).1 same i (mem_range.mpr hi)
        exact mul_left_cancel₀ (lp.1 i hi).ne' h
      have base := eq 0 hn; dsimp [pay] at base
      have base : 1=mean := by simpa [lq.2] using base
      have prefixSum k (le : k ≤ n) : (∑ j ∈ range k, q j)=F k := by
        by_cases z : k=0
        · simp [z, F]
        · have e := eq (n - k) (by omega); rw [← base] at e; dsimp [pay] at e
          rw [show n - (n - k)=k by omega] at e; dsimp [F]; simp only [z, ite_false]
          have len : n + 1 - k=n - k + 1 := by omega
          rw [len, Nat.cast_add, Nat.cast_one]; apply (eq_div_iff (by positivity)).2; linarith
      intro i hi; have h := prefixSum (i + 1) (by omega)
      rw [sum_range_succ, prefixSum i hi.le] at h
      dsimp [d]; linarith
    · intro qd
      have win i (hi : i < n) : pay i=1 := by
        have eq : (∑ j ∈ range (n - i), q j)=∑ j ∈ range (n - i), d j := by
          apply sum_congr rfl; intro j hj; exact qd j (by have := mem_range.mp hj; omega)
        dsimp [pay]; rw [eq]; exact pays i hi
      intro i hi; change pay i ≤ ∑ j ∈ range n, p j * pay j
      rw [win i hi, sum_congr rfl (fun j hj => by rw [win j (mem_range.mp hj), mul_one]), lp.2]
  refine ⟨dn, pays, ?_⟩; intro p q lp lq
  rw [oneSide p q lp lq, oneSide q p lq lp]; aesop

end MathlibExt.GameTheory.SimultaneousDemandMixing
