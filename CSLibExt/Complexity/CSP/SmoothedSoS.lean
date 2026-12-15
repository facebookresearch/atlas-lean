/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.CSP.Smoothed
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The canonical sum-of-squares relaxation for the Boolean CSP objective -/

public section

noncomputable section

open BooleanCube MvPolynomial
open scoped BigOperators

namespace Cslib.Complexity.BooleanCSP

local notation "Poly" n:max => MvPolynomial (Fin n) ℝ

variable {n k m : ℕ}

private def literalIndicator (I : Instance n k m) (c : Fin m) (z : BoolCube k)
    (i : Fin k) : Poly n :=
  C (1 / 2 : ℝ) * (1 + C (cubeVal (z i) * cubeVal (I.signs c i)) * X (I.scopes c i))

private def inputIndicator (I : Instance n k m) (c : Fin m) (z : BoolCube k) : Poly n :=
  ∏ i, literalIndicator I c z i

/-- The canonical polynomial for the fraction of satisfied constraints: use the multilinear
sign-cube indicator expansion of the predicate in each signed scope, then average over the
constraint occurrences. The coefficient `1 / m` is zero if there are no occurrences. -/
def Instance.objective (I : Instance n k m) (P : BoolCube k → Bool) : Poly n :=
  C (1 / (m : ℝ)) * ∑ c : Fin m, ∑ z : BoolCube k,
    C (if P z then (1 : ℝ) else 0) * inputIndicator I c z

private theorem literalIndicator_degree (I : Instance n k m) (c : Fin m) (z : BoolCube k)
    (i : Fin k) : (literalIndicator I c z i).totalDegree ≤ 1 := by
  unfold literalIndicator
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add, totalDegree_X, le_refl])

private theorem inputIndicator_degree (I : Instance n k m) (c : Fin m) (z : BoolCube k) :
    (inputIndicator I c z).totalDegree ≤ k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    (∑ i : Fin k, (literalIndicator I c z i).totalDegree) ≤ ∑ _ : Fin k, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ literalIndicator_degree I c z i
    _ = k := by simp

/-- The polynomial for an arity-`k` instance has total degree at most `k`. -/
theorem Instance.objective_degree (I : Instance n k m) (P : BoolCube k → Bool) :
    (I.objective P).totalDegree ≤ k := by
  unfold objective
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun c _ ↦ totalDegree_finsetSum_le fun z _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact inputIndicator_degree I c z

private theorem eval_literalIndicator (I : Instance n k m) (x : BoolCube n) (c : Fin m)
    (z : BoolCube k) (i : Fin k) :
    eval (fun j ↦ cubeVal (x j)) (literalIndicator I c z i) =
      if z i = I.inputs x c i then 1 else 0 := by
  cases hz : z i <;> cases hs : I.signs c i <;> cases hx : x (I.scopes c i) <;>
    norm_num [literalIndicator, Instance.inputs, hz, hs, hx]

private theorem eval_inputIndicator (I : Instance n k m) (x : BoolCube n) (c : Fin m)
    (z : BoolCube k) : eval (fun j ↦ cubeVal (x j)) (inputIndicator I c z) =
      if z = I.inputs x c then 1 else 0 := by
  classical
  simp only [inputIndicator, map_prod, eval_literalIndicator]
  by_cases h : z = I.inputs x c
  · subst z
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- On every signed Boolean assignment the canonical polynomial equals the satisfied fraction. -/
theorem Instance.eval_objective (I : Instance n k m) (P : BoolCube k → Bool) (x : BoolCube n) :
    eval (fun i ↦ cubeVal (x i)) (I.objective P) = I.score P x := by
  classical
  simp only [objective, score, map_mul, map_sum, eval_C, eval_inputIndicator, div_eq_mul_inv,
    one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (I.inputs x c)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The subspace of polynomials of total degree at most `d`. -/
abbrev DegreeSpace (n d : ℕ) := restrictTotalDegree (Fin n) ℝ d

/-- The polynomial one belongs to every degree space. -/
theorem constant_in_degree (n d : ℕ) : (1 : Poly n) ∈ DegreeSpace n d :=
  (mem_restrictTotalDegree _ _ _).mpr (by simp)

/-- Multiplication by a variable squared stays within the degree budget if two degrees remain. -/
theorem boolean_in_degree {d : ℕ} (hd : 2 ≤ d) (i : Fin n) (p : Poly n)
    (hp : p.totalDegree ≤ d - 2) : p * X i ^ 2 ∈ DegreeSpace n d := by
  apply (mem_restrictTotalDegree _ _ _).mpr
  refine (totalDegree_mul _ _).trans ?_
  have hx : (X i ^ 2 : Poly n).totalDegree ≤ 2 := by
    rw [pow_two]
    exact (totalDegree_mul _ _).trans (by simp)
  omega

/-- A polynomial of degree at most `d - 2` is also in the degree space for `d`. -/
theorem lower_in_degree {d : ℕ} (p : Poly n) (hp : p.totalDegree ≤ d - 2) :
    p ∈ DegreeSpace n d :=
  (mem_restrictTotalDegree _ _ _).mpr (hp.trans (Nat.sub_le ..))

/-- The square of a polynomial of degree at most half the budget stays within the budget. -/
theorem square_in_degree {d : ℕ} (p : Poly n) (hp : p.totalDegree ≤ d / 2) :
    p ^ 2 ∈ DegreeSpace n d := by
  apply (mem_restrictTotalDegree _ _ _).mpr
  rw [pow_two]
  exact (totalDegree_mul _ _).trans (by omega)

/-- **Degree-bounded pseudo-expectation on the sign cube.** A real linear map on the subspace
of polynomials of total degree at most `d`, normalized on one, respecting the Boolean square
identities whenever both inputs are within degree, and nonnegative on squares of polynomials
of degree at most `d / 2`.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (Definition 3.3, arXiv version pp. 18–19)][guruswami2022smoothed]. -/
structure PseudoExpectation (n d : ℕ) where
  /-- The linear functional on the bounded-degree subspace. -/
  expect : DegreeSpace n d →ₗ[ℝ] ℝ
  /-- The constant polynomial one has value one. -/
  normalize : expect ⟨1, constant_in_degree n d⟩ = 1
  /-- Multiplying by `X i ^ 2` does not change an expectation, within the degree budget. -/
  boolean (hd : 2 ≤ d) (i : Fin n) (p : Poly n) (hp : p.totalDegree ≤ d - 2) :
    expect ⟨p * X i ^ 2, boolean_in_degree hd i p hp⟩ = expect ⟨p, lower_in_degree p hp⟩
  /-- Squares of polynomials of degree at most half the budget have nonnegative expectation. -/
  positive (p : Poly n) (hp : p.totalDegree ≤ d / 2) :
    0 ≤ expect ⟨p ^ 2, square_in_degree p hp⟩

/-- Evaluating polynomials at any sign assignment gives a feasible pseudo-expectation at
every degree. -/
def PseudoExpectation.atAssignment (d : ℕ) (x : BoolCube n) : PseudoExpectation n d where
  expect := (aeval (fun i ↦ cubeVal (x i))).toLinearMap.comp (DegreeSpace n d).subtype
  normalize := map_one (aeval (fun i ↦ cubeVal (x i)))
  boolean _ i p _ := by
    change aeval (fun j ↦ cubeVal (x j)) (p * X i ^ 2) = aeval (fun j ↦ cubeVal (x j)) p
    simp only [map_mul, map_pow, aeval_X]
    cases hi : x i <;> norm_num [hi]
  positive p _ := by
    change 0 ≤ aeval (fun i ↦ cubeVal (x i)) (p ^ 2)
    rw [map_pow]
    exact sq_nonneg _

private theorem objective_mem (I : Instance n k m) (P : BoolCube k → Bool) {d : ℕ}
    (h : k ≤ d) : I.objective P ∈ DegreeSpace n d :=
  (mem_restrictTotalDegree _ _ _).mpr ((I.objective_degree P).trans h)

/-- **Canonical sum-of-squares relaxation value.** For a nonempty instance and an even degree
`d` at least the arity, the value is the maximum expectation of its canonical objective among
all degree-`d` pseudo-expectations.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (§3.3, arXiv version pp. 18–19)][guruswami2022smoothed]. -/
def IsCanonicalSoSValue (I : Instance n k m) (P : BoolCube k → Bool) (d : ℕ) (β : ℝ) : Prop :=
  0 < m ∧ Even d ∧ ∃ h : k ≤ d,
    IsGreatest (Set.range fun E : PseudoExpectation n d ↦
      E.expect ⟨I.objective P, objective_mem I P h⟩) β

/-- Every assignment value is at most the canonical SoS value, since evaluation at the
assignment is feasible for the relaxation. -/
theorem score_le_canonicalSoSValue {I : Instance n k m} {P : BoolCube k → Bool}
    {d : ℕ} {β : ℝ} (h : IsCanonicalSoSValue I P d β) (x : BoolCube n) : I.score P x ≤ β := by
  obtain ⟨_, _, hk, hmax⟩ := h
  apply hmax.2
  refine ⟨PseudoExpectation.atAssignment d x, ?_⟩
  change aeval (fun i ↦ cubeVal (x i)) (I.objective P) = I.score P x
  rw [aeval_eq_eval]
  exact I.eval_objective P x

/-- The canonical SoS value is at least the maximum score over all sign assignments. -/
theorem value_le_canonicalSoSValue {I : Instance n k m} {P : BoolCube k → Bool}
    {d : ℕ} {β : ℝ} (h : IsCanonicalSoSValue I P d β) : I.value P ≤ β :=
  Finset.sup'_le _ _ fun x _ ↦ score_le_canonicalSoSValue h x

end Cslib.Complexity.BooleanCSP
