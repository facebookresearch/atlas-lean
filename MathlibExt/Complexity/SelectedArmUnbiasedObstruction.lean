/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set
open scoped BigOperators

/-- **No unbiased evaluation of a winning binomial arm using the same counts.**
Observe $n$ independent trials of each of two coins. Select the first arm when its
count is at least the second, and select the second otherwise. No real function of the
two observed counts is unbiased, for every pair of interior biases, for the expected
true bias of the selected arm. This excludes signed corrections and independently
randomized reports with finite conditional mean. It does not exclude an extra trial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. The impossibility of unbiasedly evaluating the selected arm from the same
fixed-size counts is proved here. -/
theorem selected_arm_unbiased_obstruction (n : ℕ) :
    let B := fun j p => (bernsteinPolynomial ℝ n j).eval p
    let E := fun p q (f : ℕ → ℕ → ℝ) => ∑ i∈range (n+1),∑ j∈range (n+1),B i p*B j q*f i j
    ¬∃ f,∀ p∈Set.Ioo (0:ℝ) 1,∀ q∈Set.Ioo (0:ℝ) 1,
      E p q f=E p q (fun i j => if j ≤ i then p else q) := by
  classical
  intro B E; rintro ⟨f,unbiased⟩
  let b := bernsteinPolynomial ℝ n; let I := range (n+1)
  have poly (F H : ℝ[X]) (eq : ∀ z∈Set.Ioo (0:ℝ) 1,F.eval z=H.eval z) : F=H := by
    apply eq_of_infinite_eval_eq; exact (Set.Ioo_infinite zero_lt_one).mono eq
  have boundary p (hp : p∈Set.Ioo (0:ℝ) 1) : E p 1 f=E p 1 (fun i j => if j ≤ i then p else 1) := by
    let F := ∑ i∈I,∑ j∈I,C (B i p*f i j)*b j
    let H := ∑ i∈I,∑ j∈I,(C (B i p)*b j)*(if j ≤ i then C p else X)
    have ev q : F.eval q=E p q f := by simp [F,E,B,b,I,eval_finsetSum,mul_assoc,mul_comm]
    have eh q : H.eval q=E p q (fun i j => if j ≤ i then p else q) := by
      dsimp only [H,E]; simp_rw [eval_finsetSum,eval_mul,eval_C]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; split_ifs <;> simp [B,b]
    rw [←ev,←eh,poly F H (fun q hq => (ev q).trans ((unbiased p hp q hq).trans (eh q).symm))]
  have one p (h : ℕ → ℕ → ℝ) : E p 1 h=∑ i∈I,B i p*h i n := by
    dsimp only [E,B,I]; simp_rw [bernsteinPolynomial.eval_at_1]; simp [mul_ite,ite_mul]
  let F := ∑ i∈I,C (f i n)*b i
  have evalF p : F.eval p=E p 1 f := by rw [one]; simp [F,B,b,eval_finsetSum,mul_comm]
  have sumB p : (∑ i∈I,B i p)=1 := by
    simpa [I,B,eval_finsetSum] using congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)
  have target p : E p 1 (fun i j => if j ≤ i then p else 1)=1-p^n+p^(n+1) := by
    rw [one]
    have cell i (hi : i∈I) : B i p*(if n ≤ i then p else 1)=
        B i p+(if i=n then B n p*(p-1) else 0) := by
      have h := mem_range.mp hi; by_cases e : i=n
      · subst i; simp; ring
      · rw [ite_eq_right (by omega),ite_eq_right e]; ring
    rw [sum_congr rfl cell,sum_add_distrib,sumB]; simp [I,B,bernsteinPolynomial,pow_succ]; ring
  let H : ℝ[X] := 1-X^n+X^(n+1)
  have e := poly F H (fun p hp => by rw [evalF,boundary p hp,target]; simp [H])
  have deg i (hi : i∈I) : (b i).natDegree≤n := by
    dsimp only [b,bernsteinPolynomial]; rw [←C_eq_natCast,mul_assoc]
    apply (natDegree_C_mul_le ..).trans
    apply (natDegree_mul_le ..).trans; rw [natDegree_X_pow]
    have d := natDegree_pow_le (p := (1-X:ℝ[X])) (n := n-i)
    have l : (1-X:ℝ[X]).natDegree≤1 := (natDegree_sub_le ..).trans (by simp)
    have v := Nat.mul_le_mul_left (n-i) l; have idx := mem_range.mp hi; omega
  have df : F.natDegree≤n :=
    natDegree_sum_le_of_forall_le _ _ (fun i hi => (natDegree_C_mul_le ..).trans (deg i hi))
  have z := coeff_eq_zero_of_natDegree_lt (show F.natDegree<n+1 by omega)
  rw [e] at z
  rw [show H=1-X^n+X^(n+1) by rfl,coeff_add,coeff_sub,coeff_one,coeff_X_pow,coeff_X_pow] at z
  simp at z

end MathlibExt.Probability
