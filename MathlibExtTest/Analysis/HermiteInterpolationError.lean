/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.HermiteInterpolationError
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set Polynomial

namespace MathlibExtTest.Analysis.HermiteInterpolationError

open MathlibExt.Analysis.Numerical

private def testNodes (i : Fin 2) : ℝ := if i = 0 then 1 else 2

private theorem testNodes_injective : Function.Injective testNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [testNodes] at hij <;> rfl

private theorem testNodes_mem (i : Fin 2) : testNodes i ∈ Icc (0 : ℝ) 3 := by
  fin_cases i <;> norm_num [testNodes]

private theorem fourthDeriv (x : ℝ) :
    iteratedDeriv (2 * 1 + 2) (fun t : ℝ => t ^ 4) x = 24 := by
  have h1 : deriv (fun t : ℝ => t ^ 4) = fun t => 4 * t ^ 3 := by
    funext z
    simpa only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl] using
      (hasDerivAt_pow 4 z).deriv
  have h2 : deriv (fun t : ℝ => 4 * t ^ 3) = fun t => 12 * t ^ 2 := by
    funext z
    have h := ((hasDerivAt_pow 3 z).const_mul (4 : ℝ)).deriv
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl] at h
    rw [h]
    ring
  have h3 : deriv (fun t : ℝ => 12 * t ^ 2) = fun t => 24 * t := by
    funext z
    have h := ((hasDerivAt_pow 2 z).const_mul (12 : ℝ)).deriv
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
    rw [h]
    ring
  change iteratedDeriv (3 + 1) (fun t : ℝ => t ^ 4) x = 24
  rw [iteratedDeriv_succ', h1]
  change iteratedDeriv (2 + 1) (fun t : ℝ => 4 * t ^ 3) x = 24
  rw [iteratedDeriv_succ', h2]
  change iteratedDeriv (1 + 1) (fun t : ℝ => 12 * t ^ 2) x = 24
  rw [iteratedDeriv_succ', h3]
  change iteratedDeriv (0 + 1) (fun t : ℝ => 24 * t) x = 24
  rw [iteratedDeriv_succ', iteratedDeriv_zero]
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (24 : ℝ)).deriv

private theorem testContDiff :
    ContDiffOn ℝ (2 * 1 + 2 : ℕ) (fun t : ℝ => t ^ 4) (Icc 0 3) :=
  (contDiff_id.pow 4).contDiffOn

-- Every degree-bounded interpolant of t^4 at the interior nodes [1, 2] takes the value
-- -4 at the off-node point 0: the fourth derivative is 24 and the squared nodal product is
-- (0 - 1)^2 * (0 - 2)^2 = 4, so 0 - q.eval 0 = 4.
example (q : ℝ[X]) (hq : q.natDegree ≤ 3)
    (hqv : ∀ i, q.eval (testNodes i) = (testNodes i) ^ 4)
    (hqd : ∀ i, q.derivative.eval (testNodes i) =
      derivWithin (fun t : ℝ => t ^ 4) (Set.Icc 0 3) (testNodes i)) :
    q.eval 0 = -4 := by
  obtain ⟨_, _, _, _, _, _, herr⟩ :=
    exists_hermite_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 3)
      testContDiff testNodes testNodes_injective testNodes_mem
  obtain ⟨ξ, _, hr⟩ := herr q hq hqv hqd 0 (by norm_num)
  rw [fourthDeriv ξ] at hr
  have herr4 : (0 : ℝ) ^ 4 - q.eval 0 = 4 := by
    calc
      _ = (24 / (((2 * 1 + 2 : ℕ).factorial : ℕ) : ℝ)) *
          ∏ i : Fin 2, ((0 : ℝ) - testNodes i) ^ 2 := hr
      _ = 4 := by norm_num [Fin.prod_univ_two, testNodes, Nat.factorial_succ]
  have h0 : (0 : ℝ) ^ 4 = 0 := by norm_num
  rw [h0, zero_sub] at herr4
  have hneg := congrArg Neg.neg herr4
  simpa using hneg

-- At the node 1 both sides of the error formula vanish.
example : ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ (1 : ℝ) ^ 4 - p.eval 1 = 0 := by
  obtain ⟨p, hdeg, hval, hder, _, _, herr⟩ :=
    exists_hermite_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 3)
      testContDiff testNodes testNodes_injective testNodes_mem
  refine ⟨p, hdeg, ?_⟩
  obtain ⟨ξ, _, hr⟩ := herr p hdeg hval hder 1 (by norm_num)
  have hprod : ∏ i : Fin 2, ((1 : ℝ) - testNodes i) ^ 2 = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ 0)
    norm_num [testNodes]
  rw [hprod, mul_zero] at hr
  exact hr

-- Any two degree-bounded polynomials matching t^4 in value and derivative at the nodes
-- agree at every point.
example (q1 q2 : ℝ[X]) (hq1 : q1.natDegree ≤ 3)
    (hqv1 : ∀ i, q1.eval (testNodes i) = (testNodes i) ^ 4)
    (hqd1 : ∀ i, q1.derivative.eval (testNodes i) =
      derivWithin (fun t : ℝ => t ^ 4) (Set.Icc 0 3) (testNodes i))
    (hq2 : q2.natDegree ≤ 3)
    (hqv2 : ∀ i, q2.eval (testNodes i) = (testNodes i) ^ 4)
    (hqd2 : ∀ i, q2.derivative.eval (testNodes i) =
      derivWithin (fun t : ℝ => t ^ 4) (Set.Icc 0 3) (testNodes i))
    (t : ℝ) : q1.eval t = q2.eval t := by
  obtain ⟨_, _, _, _, _, huniq, _⟩ :=
    exists_hermite_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 3)
      testContDiff testNodes testNodes_injective testNodes_mem
  have e1 := huniq q1 hq1 hqv1 hqd1
  have e2 := huniq q2 hq2 hqv2 hqd2
  rw [e1, e2]

-- The Lagrange-form clause: the Hermite-Lagrange formula evaluates to -4 at 0, via `hform`
-- and the error formula.
example : evalHermiteInterpolant testNodes (fun t : ℝ => t ^ 4)
    (fun i => derivWithin (fun t : ℝ => t ^ 4) (Set.Icc 0 3) (testNodes i)) 0 = -4 := by
  obtain ⟨p, hdeg, hval, hder, hform, _, herr⟩ :=
    exists_hermite_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 3)
      testContDiff testNodes testNodes_injective testNodes_mem
  rw [← hform 0]
  obtain ⟨ξ, _, hr⟩ := herr p hdeg hval hder 0 (by norm_num)
  rw [fourthDeriv ξ] at hr
  have herr4 : (0 : ℝ) ^ 4 - p.eval 0 = 4 := by
    calc
      _ = (24 / (((2 * 1 + 2 : ℕ).factorial : ℕ) : ℝ)) *
          ∏ i : Fin 2, ((0 : ℝ) - testNodes i) ^ 2 := hr
      _ = 4 := by norm_num [Fin.prod_univ_two, testNodes, Nat.factorial_succ]
  have h0 : (0 : ℝ) ^ 4 = 0 := by norm_num
  rw [h0, zero_sub] at herr4
  have hneg := congrArg Neg.neg herr4
  simpa using hneg

-- Lagrange basis derivatives at the nodes: ℓ₀'(1) = -1 and ℓ₁'(2) = 1.
example : Lagrange.evalBasisDeriv testNodes 0 (testNodes 0) = -1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := Finset.univ_fin2
  have herase : (({0, 1} : Finset (Fin 2)).erase 0) = {1} := by decide
  simp only [Lagrange.evalBasisDeriv, Lagrange.basis, testNodes]
  rw [huniv, herase]
  simp only [Finset.prod_singleton]
  simp only [Lagrange.basisDivisor]
  norm_num [derivative_mul, derivative_C, derivative_sub, derivative_X]

example : Lagrange.evalBasisDeriv testNodes 1 (testNodes 1) = 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := Finset.univ_fin2
  have herase : (({0, 1} : Finset (Fin 2)).erase 1) = {0} := by decide
  simp only [Lagrange.evalBasisDeriv, Lagrange.basis, testNodes]
  rw [huniv, herase]
  simp only [Finset.prod_singleton]
  simp only [Lagrange.basisDivisor]
  norm_num [derivative_mul, derivative_C, derivative_sub, derivative_X]

private def endNodes (i : Fin 2) : ℝ := if i = 0 then 0 else 3

private theorem endNodes_injective : Function.Injective endNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [endNodes] at hij <;> rfl

private theorem endNodes_mem (i : Fin 2) : endNodes i ∈ Icc (0 : ℝ) 3 := by
  fin_cases i <;> norm_num [endNodes]

-- Endpoint nodes [0, 3]: every interpolant takes the value -3 at 1, exercising the
-- one-sided `derivWithin` matching at the endpoints. The squared nodal product is
-- (1 - 0)^2 * (1 - 3)^2 = 4, so 1 - q.eval 1 = 4.
example (q : ℝ[X]) (hq : q.natDegree ≤ 3)
    (hqv : ∀ i, q.eval (endNodes i) = (endNodes i) ^ 4)
    (hqd : ∀ i, q.derivative.eval (endNodes i) =
      derivWithin (fun t : ℝ => t ^ 4) (Set.Icc 0 3) (endNodes i)) :
    q.eval 1 = -3 := by
  obtain ⟨_, _, _, _, _, _, herr⟩ :=
    exists_hermite_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 3)
      testContDiff endNodes endNodes_injective endNodes_mem
  obtain ⟨ξ, _, hr⟩ := herr q hq hqv hqd 1 (by norm_num)
  rw [fourthDeriv ξ] at hr
  have herr4 : (1 : ℝ) ^ 4 - q.eval 1 = 4 := by
    calc
      _ = (24 / (((2 * 1 + 2 : ℕ).factorial : ℕ) : ℝ)) *
          ∏ i : Fin 2, ((1 : ℝ) - endNodes i) ^ 2 := hr
      _ = 4 := by norm_num [Fin.prod_univ_two, endNodes, Nat.factorial_succ]
  have h1 : (1 : ℝ) ^ 4 = 1 := by norm_num
  rw [h1] at herr4
  have hsub := congrArg (fun x => (1 : ℝ) - x) herr4
  rw [sub_sub_cancel] at hsub
  norm_num at hsub
  exact hsub

end MathlibExtTest.Analysis.HermiteInterpolationError
