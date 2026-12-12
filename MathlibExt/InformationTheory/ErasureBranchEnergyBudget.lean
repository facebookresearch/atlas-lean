/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite-depth ambiguity in binary erasure splits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, decoding setup, pp. 133–134; §2.2.3, Lemma 2.20, p. 22. Vadhan uses substitution decoding
and an elementary nonnegative tail bound. The erasure split recurrence and its finite-depth energy
estimate are derived here, not attributed as a theorem of the book.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ErasureBranchEnergyBudget
open Finset

/-- **Average on the binary erasure branch tree.** From erasure probability $p$, the two
children have erasure probabilities $p^2$ and $2p-p^2$: both copies erased versus at least
one erased for two independent copies. Average the supplied observable over equally weighted
paths of the given depth, keeping the two different synthetic channels distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, decoding setup, pp. 133–134; §2.2.3, Lemma 2.20, p. 22. Vadhan discusses decoding and
tail bounds. This erasure transform is defined here for a binary recursion, not attributed to the
book. -/
noncomputable def avg : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,f,p => f p
  | n+1,f,p => avg n (fun u ↦ (f (u^2)+f (2*u-u^2))/2) p

private theorem congrOn (n : ℕ) (f g : ℝ → ℝ) (le : ∀ p, 0 ≤ p → p ≤ 1 → f p ≤ g p)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : avg n f p ≤ avg n g p := by
  induction n generalizing f g with
  | zero => exact le p hp.1 hp.2
  | succ n ih =>
    apply ih; intro u a b; have sqlo := sq_nonneg u; have sqhi := sq_nonneg (1-u)
    have z := mul_nonneg a (sub_nonneg.mpr b)
    have x := le (u^2) sqlo (by nlinarith); have y := le (2*u-u^2) (by nlinarith) (by nlinarith)
    linarith

private theorem lin (n : ℕ) (f g : ℝ → ℝ) (a b p : ℝ) :
    avg n (fun x ↦ a*f x+b*g x) p = a*avg n f p+b*avg n g p := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]; rw [← ih]; congr 1; funext x; ring

/-- **Finite-depth ambiguity budget.** At every level of the split tree the average
erasure probability stays at the root's value. Writing uncertainty as $u(1-u)$, its mean
decreases each step by its previous mean square. The sum of all those mean squares through
any finite depth is therefore at most the root uncertainty. For $0<e≤1/2$, this bounds the
sum of the probabilities of being in $[e,1-e]$ by that budget divided by $e^2(1-e)^2$.
This bounds cumulative intermediate occupancy without asserting a particular scaling exponent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, decoding setup, pp. 133–134; §2.2.3, Lemma 2.20, p. 22. Vadhan uses nonnegative
quantities to control tails. The telescoping resource bound for binary erasure splitting is
derived here. -/
theorem budget (p e : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (he : 0 < e ∧ e ≤ 1 / 2) (N : ℕ) :
    let H := fun x : ℝ ↦ x*(1-x); let M := fun x : ℝ ↦ if e≤x ∧ x≤1-e then (1:ℝ) else 0
    avg N id p = p ∧ avg N H p + (∑ k ∈ range N,avg k (fun x ↦ (H x)^2) p) = H p ∧
      (H e)^2*(∑ k ∈ range N,avg k M p) ≤ H p := by
  intro H M
  have first (n : ℕ) : avg n id p=p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : (fun u : ℝ ↦ (id (u^2)+id (2*u-u^2))/2)=id := by funext; simp
      simpa only [avg,eq] using ih
  have one (n : ℕ) : avg (n+1) H p=avg n H p-avg n (fun x ↦ (H x)^2) p := by
    have eq : (fun u : ℝ ↦ (H (u^2)+H (2*u-u^2))/2) = fun x ↦ 1*H x+(-1)*(H x)^2 := by
      funext; dsimp [H]; ring
    simp only [avg,eq,lin]; ring
  have energy (n : ℕ) : avg n H p+(∑ k ∈ range n,avg k (fun x ↦ (H x)^2) p)=H p := by
    induction n with
    | zero => simp [avg]
    | succ n ih => rw [one,sum_range_succ]; linarith
  have bound (n : ℕ) : (H e)^2*avg n M p ≤ avg n (fun x ↦ (H x)^2) p := by
    have le := congrOn n (fun x ↦ (H e)^2*M x+0*M x) (fun x ↦ (H x)^2) (by
      intro x lo hi; dsimp [M,H]; split_ifs with h
      · have c := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
        have pos := mul_nonneg he.1.le (show 0 ≤ 1-e by linarith [he.2])
        nlinarith only [c,pos,sq_nonneg (x*(1-x)-e*(1-e))]
      · simpa only [mul_zero,add_zero] using sq_nonneg (x*(1-x))) p hp
    rw [lin] at le; simpa only [zero_mul,add_zero] using le
  have z : 0 ≤ avg N H p := by
    have zh := congrOn N (fun x ↦ 0*H x+0*H x) H
      (fun x l h ↦ by simp [H,mul_nonneg l (sub_nonneg.mpr h)]) p hp
    rw [lin] at zh; simpa only [zero_mul,zero_add] using zh
  refine ⟨first N,energy N,?_⟩; rw [mul_sum]
  linarith [sum_le_sum (s := range N) (fun k _ ↦ bound k),energy N]

end MathlibExt.InformationTheory.ErasureBranchEnergyBudget
