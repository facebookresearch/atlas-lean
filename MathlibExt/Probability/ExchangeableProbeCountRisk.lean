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
# Risk of exchangeable probe multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan analyzes averaging with independent or pairwise independent observations. Here the probes
may repeat and be dependent; homogeneous second moments of their counts suffice.
-/

@[expose] public section
namespace MathlibExt.Probability.ExchangeableProbeCountRisk
open Finset
variable {I S : Type*} [Fintype I] [Fintype S]

/-- **Probe sum on a finite population.** A schedule specifies how often each key is
inspected. Add the scores with their multiplicities. For a positive fixed total number
of inspections divide this sum by that total to get a sample average.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan forms an empirical average. Here repetitions are represented by a count vector, without
assuming independent probes. -/
noncomputable def obs (c : S → I → ℕ) (f : I → ℝ) (s : S) := ∑ i,(c s i:ℝ)*f i

/-- **Exact risk from two count moments.** For a finite population, take a centered score
and a finite probability law over schedules. Suppose all keys have a common count mean and
a common second moment $d$, and the count-product mean is $b$ for every distinct pair.
Then the probe sum is unbiased at zero and has squared risk $(d-b)$ times the population's
squared norm. In particular a fixed-total exchangeable design needs no independent positions.
The identities allow signed weights; nonnegative unit-sum weights give probability expectations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Proposition 3.28 analyzes pairwise independent trials. This moment identity instead allows
dependent probe counts with a common off-diagonal moment. -/
theorem risk (p : S → ℝ) (c : S → I → ℕ) (f : I → ℝ) (m d b : ℝ)
    (zero : ∑ i, f i = 0) (first : ∀ i, (∑ s, p s * (c s i : ℝ)) = m)
    (diag : ∀ i, (∑ s, p s * (c s i : ℝ) ^ 2) = d)
    (off : ∀ i j, i ≠ j → (∑ s, p s * ((c s i : ℝ) * (c s j : ℝ))) = b) :
    (∑ s,p s*obs c f s)=0 ∧ (∑ s,p s*(obs c f s)^2)=(d-b)*(∑ i,f i^2) := by
  classical
  constructor
  · unfold obs; simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]
    simp_rw [← sum_mul,first,← mul_sum,zero,mul_zero]
  · have pair i j : (∑ s,p s*((c s i:ℝ)*(c s j:ℝ)))=b+(if i=j then d-b else 0) := by
      by_cases eq : i=j
      · subst j; simpa [← sq] using diag i
      · simp [eq,off i j eq]
    have row s : p s*obs c f s^2 = ∑ i, ∑ j,(p s*((c s i:ℝ)*(c s j:ℝ)))*(f i*f j) := by
      unfold obs; rw [sq,sum_mul_sum]; simp_rw [mul_sum]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; ring
    simp_rw [row]; rw [sum_comm]; apply Eq.trans (sum_congr rfl fun i _ ↦ sum_comm ..)
    simp_rw [← sum_mul,pair,add_mul,sum_add_distrib,ite_mul,zero_mul]
    simp [← mul_sum,zero,sq]

/-- **Balanced integer counts give the smallest diagonal budget.** If a finite schedule
on $N$ keys uses $Nq+r$ probes, the sum of squared counts is at least the budget realized
by $N-r$ counts of $q$ and $r$ counts of $q+1$ for $0≤r<N$. Equality requires every count
to be one of those two integers. The proof records the full nonnegative excess and so also
covers zero counts. For a fixed-total homogeneous design the diagonal and off-diagonal
moments are linked by squaring the total; reducing the diagonal thus reduces centered risk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68.
Vadhan does not optimize repetition multiplicities. This integer balancing certificate for the
second moments is derived here. -/
theorem balance (v : I → ℕ) (q r : ℕ) (total : (∑ i, v i) = Fintype.card I * q + r) :
    let n : ℤ := Fintype.card I; let budget := n*(q:ℤ)^2 + r*(2*(q:ℤ)+1)
    budget ≤ ∑ i,(v i:ℤ)^2 ∧ ((∑ i,(v i:ℤ)^2)=budget ↔ ∀ i,v i=q ∨ v i=q+1) := by
  intro n budget
  let gap := fun i ↦ ((v i:ℤ)-q)*((v i:ℤ)-(q+1))
  have nn i : 0 ≤ gap i := by
    dsimp [gap]; by_cases h : v i ≤ q
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
    · apply mul_nonneg <;> omega
  have mass : (∑ i,(v i:ℤ))=n*q+r := by dsimp [n]; exact_mod_cast total
  have id : (∑ i,(v i:ℤ)^2)-budget = ∑ i,gap i := by
    have ex i : gap i=(v i:ℤ)^2-(v i:ℤ)*(2*(q:ℤ)+1)+q*(q+1:ℤ) := by dsimp [gap]; ring
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,← sum_mul,mass,sum_const,nsmul_eq_mul]
    dsimp [budget,n]; ring
  refine ⟨sub_nonneg.mp (id ▸ sum_nonneg fun i _ ↦ nn i),?_⟩
  rw [← sub_eq_zero,id,sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)]
  simp only [mem_univ,true_implies]
  constructor <;> intro h i
  · have z := mul_eq_zero.mp (h i); omega
  · rcases h i with e|e <;> simp [gap,e]

end MathlibExt.Probability.ExchangeableProbeCountRisk
