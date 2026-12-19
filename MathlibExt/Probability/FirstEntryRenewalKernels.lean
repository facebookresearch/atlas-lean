/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite-time first-entry renewal equations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. Vadhan defines a
half-probability hitting threshold. The time-and-site decomposition, triangular inversion and
uniqueness for a target set are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstEntryRenewalKernels
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Unrestricted time marginal.** From a specified starting site, sum weights of walks
ending at the specified destination after exactly the given number of transitions. A
nonnegative unit-row transition table gives the probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. Vadhan describes one-step row
evolution. This notation iterates the walk from a point mass. -/
noncomputable def walk (P : I → I → ℝ) : ℕ → I → I → ℝ
  | 0,i,j => if i=j then 1 else 0
  | n+1,i,j => ∑ k, P i k * walk P n k j

/-- **Time and site of first entry.** Stop as soon as a member of the marked set is reached,
including at the initial time. The function specifies the mass entering at exactly one time
and site, not the cumulative chance of some visit by that time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. Definition 2.48 uses a
cumulative target visit probability. The first-entry table for a whole set is defined here. -/
noncomputable def entry (P : I → I → ℝ) (T : Finset I) : ℕ → I → I → ℝ
  | 0,i,j => if i ∈ T ∧ i=j then 1 else 0
  | n+1,i,j => if i ∈ T then 0 else ∑ k, P i k * entry P T n k j

/-- **Marked time-and-site renewal equation.** On a finite state space, for any marked
endpoint, the unrestricted time marginal is the convolution of the first-entry mass and the
remaining unrestricted walk. Sum over all possible first-entry sites and times. The identity
is algebraic for real tables; for a Markov law it partitions by mutually exclusive events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. The source describes graph
walks and hitting thresholds. This time-resolved convolution for a target set is proved here. -/
theorem renewal (P : I → I → ℝ) (T : Finset I) (n : ℕ) (i j : I) (hj : j ∈ T) :
    walk P n i j = ∑ k ∈ range (n+1), ∑ a ∈ T, entry P T k i a * walk P (n-k) a j := by
  induction n generalizing i with
  | zero => by_cases e : i=j <;> simp [walk,entry,e,hj,mul_ite]
  | succ n ih =>
    rw [sum_range_succ']; by_cases hi : i ∈ T
    · simp [entry,hi,ite_mul]
    · simp only [entry,hi,ite_false,false_and,zero_mul,sum_const_zero,add_zero,
        Nat.succ_sub_succ_eq_sub]
      rw [walk]; simp_rw [ih]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro k _
      rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_mul]
      apply sum_congr rfl; intro b _; ring

/-- **Recover first entry from earlier times.** For a marked endpoint in a finite walk,
subtract all contributions entering strictly earlier from its unrestricted time marginal.
The remainder is precisely the mass of first entry there now. This inversion does not need
an inverse transition matrix, transience or a positive chance of reaching the target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. The exact recursive subtraction
is derived here, not the book's numerical hitting-time bound. -/
theorem invert (P : I → I → ℝ) (T : Finset I) (n : ℕ) (i j : I) (hj : j ∈ T) :
    entry P T n i j = walk P n i j -
      ∑ k ∈ range n, ∑ a ∈ T, entry P T k i a * walk P (n-k) a j := by
  have h := renewal P T n i j hj; rw [sum_range_succ] at h
  simp only [Nat.sub_self,walk,mul_ite,mul_one,mul_zero,sum_ite_eq',hj,ite_true] at h; linarith

/-- **Uniqueness of the marked convolution inverse.** On a finite state space the
unrestricted marginals and the marked set determine all first-entry masses at marked sites.
Any proposed table satisfying the same convolution equations there must agree at every time.
The values postulated for unmarked destinations play no role.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. The book specifies the
transition matrix. The uniqueness conclusion for first-entry recovery is derived here. -/
theorem unique (P : I → I → ℝ) (T : Finset I) (F : ℕ → I → I → ℝ)
    (h : ∀ n i j, j ∈ T → walk P n i j =
      ∑ k ∈ range (n + 1), ∑ a ∈ T, F k i a * walk P (n - k) a j) (n : ℕ) :
    ∀ i j, j ∈ T → F n i j = entry P T n i j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hj; have e := h n i j hj; rw [sum_range_succ] at e
    simp only [Nat.sub_self,walk,mul_ite,mul_one,mul_zero,sum_ite_eq',hj,ite_true] at e
    have same : (∑ k ∈ range n, ∑ a ∈ T, F k i a * walk P (n-k) a j) =
        ∑ k ∈ range n, ∑ a ∈ T, entry P T k i a * walk P (n-k) a j := by
      apply sum_congr rfl; intro k hk; apply sum_congr rfl; intro a ha
      rw [ih k (mem_range.mp hk) i a ha]
    rw [invert P T n i j hj]; linarith

end MathlibExt.Probability.FirstEntryRenewalKernels
