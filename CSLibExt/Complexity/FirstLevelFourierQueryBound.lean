/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open BooleanCube

private def visits {E : Type*} : DecisionTree E → (E → Bool) → List E
  | .leaf _,_ => []
  | .node i l r,x => i :: (if x i then visits l x else visits r x)
private lemma mem_visits {E : Type*} [DecidableEq E] (T : DecisionTree E) (x : E → Bool) (i : E) :
    i ∈ visits T x ↔ i ∈ T.queried x := by
  induction T with
  | leaf => simp [visits,queried]
  | node j l r hl hr => cases e : x j <;> simp [visits,queried,e,hl,hr]
private def before {E : Type*} [DecidableEq E] (i j : E) : List E → Bool
  | [] => false
  | e :: es => if e=j then false else if e=i then decide (j ∈ es) else before i j es
private lemma dichotomy {E : Type*} [DecidableEq E] (i j : E) (ne : i ≠ j) (l : List E) :
    ((i ∈ l ∧ j ∈ l) ↔ before i j l = true ∨ before j i l = true) ∧
    ¬(before i j l = true ∧ before j i l = true) := by
  induction l with
  | nil => simp [before]
  | cons e l ih =>
    by_cases hi : e=i <;> by_cases hj : e=j <;>
      simp_all only [before,ite_true,ite_false,Bool.false_eq_true,decide_eq_true_eq,List.mem_cons,
      true_or,false_or,or_false,true_and,and_true,false_and,and_false,not_false_eq_true,
      ne_eq] <;> grind
private lemma hit_flip {n} (T : DecisionTree (Fin n)) (x : BoolCube n) (j : Fin n) :
    j ∈ visits T (flipCoord x j) ↔ j ∈ visits T x := by
  induction T with
  | leaf => simp [visits]
  | node e l r hl hr =>
    by_cases h : e=j
    · simp [visits,h]
    · cases b : x e <;> simp [visits,h,b,hl,hr]
private lemma before_flip {n} (T : DecisionTree (Fin n)) (x : BoolCube n) (i j : Fin n) :
    before i j (visits T (flipCoord x j)) = before i j (visits T x) := by
  induction T with
  | leaf => rfl
  | node e l r hl hr =>
    by_cases hj : e=j
    · simp [visits,before,hj]
    · by_cases hi : e=i
      · subst e; cases b : x i <;> simp [visits,before,hj,b,hit_flip]
      · cases b : x e <;> simp [visits,before,hj,hi,b,hl,hr]
private lemma cancel {n} (i : Fin n) (h : BoolCube n → ℝ) (neg : ∀ x, h (flipCoord x i) = -h x) :
    (𝔼 x, h x) = 0 := by
  have eq := expect_comp_flipCoord h i; simp only [neg,expect_neg_distrib] at eq; linarith

/-- **First-level Fourier bound for bit-query algorithms.** Evaluate a finite binary decision
tree on independent uniform sign bits, assigning a real value to each of the two possible
output symbols. For each coordinate, its first-level coefficient is the mean of its sign
times the computed value. The square of their sum is at most the mean squared output times
the expected number of distinct coordinates queried. Repeated tests are allowed and are
counted once on each input path.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The OS inequality, p. 232 (proof pp. 234–235), bounds the sum of singleton
coefficients by the quadratic norm times the square root of optimal expected query cost. The
squared uniform-input estimate for a supplied tree, counting distinct positions even on
repeated-query paths, is proved here. -/
theorem first_level_fourier_query_bound {n : ℕ} (T : DecisionTree (Fin n)) (v : Bool → ℝ) :
    let f := fun x : BoolCube n => v (T.eval x)
    (∑ i, boolFourierCoeff n f {i})^2 ≤ (𝔼 x, f x^2) * 𝔼 x, ((T.queried x).card:ℝ) := by
  classical
  intro f
  let term (i : Fin n) (x : BoolCube n) := if i ∈ T.queried x then cubeVal (x i) else 0
  have miss (i : Fin n) :
      (𝔼 x : BoolCube n, if i ∈ T.queried x then 0 else f x*cubeVal (x i)) = 0 := by
    apply cancel i; intro x
    have h := hit_flip T x i; simp only [mem_visits] at h
    by_cases e : i ∈ T.queried x
    · simp [e,h]
    · have same := T.eval_eq_of_agree_on_queried x (flipCoord x i) (by
        intro j hj; exact flipCoord_apply_of_ne x fun eq => e (eq ▸ hj))
      simp [f,e,h,same]
  have coeff (i : Fin n) : boolFourierCoeff n f {i} = 𝔼 x, f x * term i x := by
    rw [boolFourierCoeff_eq_expect]; simp only [cubeChi_singleton]
    rw [← add_zero (𝔼 x, f x * term i x), ← miss i, ← expect_add_distrib]
    apply expect_congr rfl; intro x _; by_cases e : i ∈ T.queried x <;> simp [term,e]
  let cross (i j : Fin n) (x : BoolCube n) := if before i j (visits T x) then
    cubeVal (x i)*cubeVal (x j) else 0
  have cross0 (i j : Fin n) (ne : i ≠ j) : (𝔼 x, cross i j x) = 0 := by
    apply cancel j; intro x; dsimp only [cross]; rw [before_flip,flipCoord_apply_of_ne x ne]
    split <;> simp
  have mixed (i j : Fin n) (ne : i ≠ j) : (𝔼 x, term i x*term j x) = 0 := by
    have dec (x) : term i x*term j x = cross i j x + cross j i x := by
      have h := dichotomy i j ne (visits T x); simp only [mem_visits] at h
      dsimp only [term,cross]; by_cases a : i ∈ T.queried x <;> by_cases b : j ∈ T.queried x <;>
        cases p : before i j (visits T x) <;> cases q : before j i (visits T x) <;>
        simp_all [mul_comm]
    simp_rw [dec]; rw [expect_add_distrib,cross0 i j ne,cross0 j i ne.symm,add_zero]
  have second : (𝔼 x, (∑ i, term i x)^2) = 𝔼 x, ((T.queried x).card:ℝ) := by
    simp only [sq,sum_mul,mul_sum,expect_sum_comm]
    conv_lhs => rw [sum_comm]
    have reduce (i : Fin n) : (∑ j, 𝔼 x, term i x*term j x) =
        𝔼 x, if i ∈ T.queried x then (1:ℝ) else 0 := by
      rw [sum_eq_single i (fun j _ h => mixed i j h.symm) (by simp)]
      apply expect_congr rfl; intro x _; by_cases e : i ∈ T.queried x <;> simp [term,e]
    simp_rw [reduce]; rw [← expect_sum_comm]; simp
  simp_rw [coeff]; rw [← expect_sum_comm]; simp_rw [← mul_sum]
  exact (expect_mul_sq_le_sq_mul_sq univ f (fun x => ∑ i, term i x)).trans_eq (by rw [second])

end StatMech.OSSS.DecisionTree
