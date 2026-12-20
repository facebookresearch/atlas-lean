/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Risk from unvisited categories in a sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan estimates an oracle average by sampling and expands second moments of sums; the source
does not use the default-filling rule, and the bias and squared-error identities are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnseenCategoryImputationRisk
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Error from retaining the defaults of unvisited categories.** Each category has
a fixed contribution to the target total. The signed difference $d_i$ already includes
its target weight and is default minus truth. After any visit the actual contribution is
known, regardless of how many more visits occur. Only missed categories contribute error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan studies estimating an oracle average from random samples; the source does not use this
default-filling rule, which is defined here. -/
noncomputable def error {n : ℕ} (d : I → ℝ) (x : Fin n → I) :=
  ∑ i,if ∀ k,x k ≠ i then d i else 0

/-- **Exact signed bias and squared imputation risk.** Draw $n$ categories iid from
a finite normalized distribution. A specified category stays unseen with probability
$(1-p_i)^n$. Two distinct categories stay unseen together with probability
$(1-p_i-p_j)^n$; a repeated index uses the single-category probability instead. Weight
these probabilities by the signed default errors for the bias and their pairwise products
for mean squared error. At $n=0$ the convention $0^0=1$ includes all defaults. The finite
sum identities extend to signed normalized weights, but probabilities require nonnegativity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
These passages cover estimating a mean from a random sample and expanding the square of a sum
into pairwise terms. The omission probabilities $(1-p_i)^n$ and $(1-p_i-p_j)^n$ and both
identities are derived here. -/
theorem moments (p d : I → ℝ) (norm : ∑ i, p i = 1) (n : ℕ) :
    let mass := fun x : Fin n → I ↦ ∏ k,p (x k)
    let miss := fun i j ↦ if i=j then (1-p i)^n else (1-p i-p j)^n
    (∑ x,mass x*error d x)=(∑ i,d i*(1-p i)^n) ∧
      (∑ x,mass x*(error d x)^2)=∑ i,∑ j,d i*d j*miss i j := by
  classical
  intro mass miss
  have avoid (S : Finset I) : (∑ x : Fin n → I,if ∀ k,x k ∉ S then mass x else 0)=
      (1-∑ i ∈ S,p i)^n := by
    let v := fun i ↦ if i ∈ S then 0 else p i
    have term x : (if ∀ k,x k ∉ S then mass x else 0)=∏ k : Fin n,v (x k) := by
      by_cases all : ∀ k,x k ∉ S
      · rw [ite_eq_left all]; exact prod_congr rfl (fun k _ ↦ (ite_eq_right (all k)).symm)
      · rw [ite_eq_right all]; symm; push Not at all; obtain ⟨k,h⟩ := all
        exact prod_eq_zero (mem_univ k) (ite_eq_left h)
    simp_rw [term]; rw [← Fintype.prod_sum (fun (_ : Fin n) i ↦ v i)]
    have sum : (∑ i,v i)=1-∑ i ∈ S,p i := by
      have pt i : v i=p i-(if i ∈ S then p i else 0) := by by_cases h : i ∈ S <;> simp [v,h]
      simp_rw [pt,sum_sub_distrib,norm,sum_ite_mem,univ_inter]
    simp [sum]
  let z := fun (x : Fin n → I) i ↦ if ∀ k,x k ≠ i then d i else 0
  have first i : (∑ x,mass x*z x i)=d i*(1-p i)^n := by
    have h := avoid {i}; simp only [mem_singleton,sum_singleton] at h
    rw [← h,mul_sum]; apply sum_congr rfl; intro x _; dsimp [z]; split_ifs <;> ring
  have pair i j : (∑ x,mass x*(z x i*z x j))=d i*d j*miss i j := by
    have h := avoid {i,j}
    have row : (1-∑ k ∈ ({i,j}:Finset I),p k)^n=miss i j := by
      by_cases eq : i=j <;> simp [miss,eq,sub_sub]
    rw [← row,← h,mul_sum]; apply sum_congr rfl; intro x _
    dsimp [z]; simp only [mem_insert,mem_singleton,not_or,forall_and]
    split_ifs <;> simp_all ; ring
  constructor
  · unfold error; change (∑ x,mass x*(∑ i,z x i))=_; simp_rw [mul_sum]
    rw [sum_comm]; simp_rw [first]
  · have expand x : (error d x)^2=∑ i,∑ j,z x i*z x j := by
      change (∑ i,z x i)^2=_; simp_rw [sq,sum_mul,mul_sum]
    simp_rw [expand,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; simp_rw [pair]

end MathlibExt.Probability.UnseenCategoryImputationRisk
