/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Unbiased scores from finite first-success transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided error and repetitions, pp. 19–23. Vadhan uses independent repetition to
reduce one-sided error. The inverse problem for payments on the stopped transcript is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout
open Finset Polynomial

/-- **Payment polynomial for a capped first-success experiment.** At failure rate
$q$, a success on the next read has weight $1-q$ and otherwise the experiment continues.
The payment at index $i$ is for a first success after $i$ failures, or for timeout when
$i$ equals the cap. Entries beyond that cap are not used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided error and repetitions, pp. 19–23. Vadhan reduces one-sided error by
repeated trials. The score on the stopped transcript is specified here. -/
noncomputable def payment : ℕ → (ℕ → ℝ) → ℝ[X]
  | 0,g => C (g 0)
  | n+1,g => (1-X)*C (g 0)+X*payment n (fun i ↦ g (i+1))

private theorem order_zero (n : ℕ) (g : ℕ → ℝ) : (payment n g).eval 0=g 0 := by
  cases n <;> simp [payment]

/-- **Uniqueness and inversion of capped transcript scores.** The expected payment
as a polynomial in the failure rate has constant term $g_0$ and coefficient
$g_{i+1}-g_i$ at each degree $i+1$ through the cap. Two scoring rules agree in expectation
at every interior Bernoulli bias exactly when all their used payments coincide. For any
positive cap, unbiased estimation of the success probability by a deterministic score
therefore requires a unit payment for immediate success and zero for every other report,
including timeout. This does not say that stopping times contain no other information.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided error and repetitions, pp. 19–23. Vadhan discusses independent
repetitions of a one-sided decision procedure. The inverse expectation law for its censored
transcript is proved here. -/
theorem inversion (n : ℕ) (g : ℕ → ℝ) :
    (payment n g).coeff 0=g 0 ∧ (∀ i<n,(payment n g).coeff (i+1)=g (i+1)-g i) ∧
      (∀ h : ℕ → ℝ,(∀ q ∈ Set.Ioo (0:ℝ) 1,(payment n g).eval q=(payment n h).eval q) ↔
        ∀ i≤n,g i=h i) ∧
      (0<n → ((∀ q ∈ Set.Ioo (0:ℝ) 1,(payment n g).eval q=1-q) ↔
        ∀ i≤n,g i=if i=0 then 1 else 0)) := by
  have zero k (f : ℕ → ℝ) : (payment k f).coeff 0=f 0 := by rw [coeff_zero_eq_eval_zero,order_zero]
  have coeff k (f : ℕ → ℝ) (i : ℕ) (hi : i<k) : (payment k f).coeff (i+1)=f (i+1)-f i := by
    induction k generalizing i f with
    | zero => omega
    | succ k ih =>
      cases i with
      | zero => simp [payment,sub_mul,coeff_X_mul,zero]; ring
      | succ i => simp only [payment,sub_mul,one_mul,coeff_add,coeff_sub,coeff_C,coeff_X_mul];
                  simpa using ih (fun j ↦ f (j+1)) i (by omega)
  have extPay k (a b : ℕ → ℝ) (h : ∀ i≤k,a i=b i) : payment k a=payment k b := by
    induction k generalizing a b with
    | zero => simp [payment,h 0 (by omega)]
    | succ k ih =>
      rw [payment,payment,h 0 (by omega),
        ih (fun j ↦ a (j+1)) (fun j ↦ b (j+1)) (fun j hj ↦ h _ (by omega))]
  have inv (h : ℕ → ℝ) :
      (∀ q ∈ Set.Ioo (0:ℝ) 1,(payment n g).eval q=(payment n h).eval q) ↔ ∀ i≤n,g i=h i := by
    constructor
    · intro all; have eq := Polynomial.eq_of_infinite_eval_eq (payment n g) (payment n h)
        ((Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono all)
      intro i bound; induction i with
      | zero => rw [← zero n g,← zero n h,eq]
      | succ i ih => have s := congrArg (fun P : ℝ[X] ↦ P.coeff (i+1)) eq
                     change (payment n g).coeff (i+1)=(payment n h).coeff (i+1) at s
                     rw [coeff n g i (by omega),coeff n h i (by omega)] at s
                     linarith [ih (by omega)]
    · intro all q _; rw [extPay n g h all]
  refine ⟨zero n g,coeff n g,inv,?_⟩; intro nz
  have z k : payment k (fun _ ↦ 0)=0 := by
    induction k with
    | zero => simp [payment]
    | succ k ih => simp [payment,ih]
  let h := fun i : ℕ ↦ if i=0 then (1:ℝ) else 0
  have ref : payment n h=1-X := by cases n with | zero => omega | succ k => simp [payment,h,z]
  simpa only [ref,eval_sub,eval_one,eval_X] using inv h

end MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout
