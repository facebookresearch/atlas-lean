/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.AlgebraicComputationTree
import Mathlib.Tactic.NormNum

/-!
# Algebraic computation tree tests

Concrete runs test input and ancestor operands, the three sign tests, the two partial arithmetic
operations, and vertex costs. Separate examples check decision correctness and minimal cost.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open AlgebraicComputationTree

private def positive : Program 1 0 :=
  .branch .positive (.inl 0) (.compute (.sqrt (.inl 0)) (.leaf true)) (.leaf false)

private theorem positive_one : positive.Evaluates (fun _ ↦ 1) Fin.elim0 true 3 :=
  .yes (.positive (by norm_num)) (.compute (.sqrt (by norm_num)) (.leaf _ true))

example : positive.Evaluates (fun _ ↦ 0) Fin.elim0 false 2 :=
  .no (by intro h; cases h with | positive h => exact lt_irrefl 0 h) (.leaf _ false)

private def positiveTree : AlgebraicComputationTree 1 where
  program := positive
  total x := by
    by_cases hx : 0 < x 0
    · exact ⟨true, 3, .yes (.positive hx) (.compute (.sqrt hx.le) (.leaf _ true))⟩
    · exact ⟨false, 2, .no (by intro h; cases h with | positive h => exact hx h) (.leaf _ false)⟩

private theorem positiveTree_solves : positiveTree.Solves {x | 0 < x 0} := by
  constructor
  intro x b k run
  change b = true ↔ 0 < x 0
  cases run with
  | yes test run =>
      cases run with
      | compute _ run =>
          cases run
          exact ⟨fun _ => by cases test with | positive h => exact h, fun _ => rfl⟩
  | no test run =>
      cases run
      exact ⟨Bool.noConfusion, fun h => False.elim (test (.positive h))⟩

-- The maximum is the longer reached path, not the length on the zero input.
example : positiveTree.complexity = 3 := by
  apply positiveTree.complexity_spec.unique
  constructor
  · exact ⟨(fun _ ↦ 1), true, positive_one⟩
  · rintro k ⟨x, b, run⟩
    cases run with
    | yes _ run => cases run with | compute _ run => cases run; decide
    | no _ run => cases run; decide

-- A client obtains the membership answer from a successful public evaluation.
example (x : Fin 1 → ℝ) (h : positiveTree.program.Evaluates x Fin.elim0 true 3) : 0 < x 0 :=
  positiveTree_solves.correct h |>.mp rfl

private def deadDivision : Program 1 0 :=
  .compute (.binary .sub (.inl 0) (.inl 0))
    (.branch .zero (.inr 0) (.leaf true) (.compute (.constant .div 1 (.inr 0)) (.leaf false)))

private theorem deadDivision_run (x : Fin 1 → ℝ) :
    deadDivision.Evaluates x Fin.elim0 true 3 := by
  refine .compute (.binary (.sub (x 0) (x 0))) (.yes (.zero ?_) (.leaf _ true))
  simp

private def deadDivisionTree : AlgebraicComputationTree 1 :=
  ⟨deadDivision, fun x => ⟨true, 3, deadDivision_run x⟩⟩

-- The four-vertex syntactic path through the zero divisor is never followed.
example : deadDivisionTree.complexity = 3 := by
  apply deadDivisionTree.complexity_spec.unique
  constructor
  · exact ⟨(fun _ ↦ 0), true, deadDivision_run _⟩
  · rintro k ⟨x, b, run⟩
    exact le_of_eq (run.unique (deadDivision_run x)).2

private def quotient : Program 1 0 := .compute (.constant .div 2 (.inl 0)) (.leaf true)

example : quotient.Evaluates (fun _ ↦ 1) Fin.elim0 true 2 :=
  .compute (.constant (.div 2 1 one_ne_zero)) (.leaf _ true)

example (b : Bool) (k : ℕ) : ¬ quotient.Evaluates (fun _ ↦ 0) Fin.elim0 b k := by
  intro run
  cases run with
  | compute step _ =>
      cases step with
      | constant result => cases result with | div _ _ h => exact h rfl

private def rootTest : Program 1 0 :=
  .compute (.sqrt (.inl 0)) (.branch .nonneg (.inr 0) (.leaf true) (.leaf false))

example : rootTest.Evaluates (fun _ ↦ 0) Fin.elim0 true 3 := by
  refine .compute (.sqrt (le_refl (0 : ℝ))) (.yes (.nonneg ?_) (.leaf _ true))
  exact Real.sqrt_nonneg 0

example (b : Bool) (k : ℕ) : ¬ rootTest.Evaluates (fun _ ↦ -1) Fin.elim0 b k := by
  intro run
  cases run with
  | compute step _ => cases step with | sqrt h => exact (by norm_num : ¬ (0 : ℝ) ≤ -1) h

-- After two operations the second-most-recent value is still available.
example :
    ((.compute (.binary .add (.inl 0) (.inl 0))
        (.compute (.constant .mul 0 (.inr 0))
          (.branch .positive (.inr (Fin.succ 0)) (.leaf true) (.leaf false)))) : Program 1 0).Evaluates
      (fun _ ↦ 1) Fin.elim0 true 4 := by
  refine .compute (.binary (.add 1 1)) (.compute (.constant (.mul 0 (1 + 1)))
    (.yes (.positive ?_) (.leaf _ true)))
  norm_num

private def acceptEmpty : AlgebraicComputationTree 0 :=
  ⟨.leaf true, fun _ => ⟨true, 1, .leaf Fin.elim0 true⟩⟩

private theorem acceptEmpty_all : acceptEmpty.Solves Set.univ := by
  constructor
  intro x b k run
  cases run
  simp

private theorem acceptEmpty_cost : acceptEmpty.complexity = 1 := by
  apply acceptEmpty.complexity_spec.unique
  constructor
  · exact ⟨Fin.elim0, true, .leaf Fin.elim0 true⟩
  · rintro k ⟨x, b, run⟩
    cases run
    exact le_rfl

example : membershipComplexity (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
  have hmin := membershipComplexity_spec Set.univ ⟨acceptEmpty, acceptEmpty_all⟩
  apply le_antisymm
  · simpa only [acceptEmpty_cost, ENat.natCast_one] using
      hmin.2 (show (acceptEmpty.complexity : ℕ∞) ∈ _ from ⟨⟨acceptEmpty, acceptEmpty_all⟩, rfl⟩)
  · obtain ⟨T, hT⟩ := hmin.1
    rw [← hT]
    obtain ⟨_, _, run⟩ := T.val.complexity_spec.1
    have one_le {m : ℕ} {p : Program 0 m} {x : Fin 0 → ℝ} {r : Fin m → ℝ}
        {b : Bool} {k : ℕ} (h : p.Evaluates x r b k) : 1 ≤ k := by
      cases h <;> exact Nat.succ_pos _
    change 1 ≤ (T.val.complexity : ℕ∞)
    exact_mod_cast one_le run

example {n : ℕ} (W : Set (Fin n → ℝ)) (h : ¬ ∃ T : AlgebraicComputationTree n, T.Solves W) :
    membershipComplexity W = ⊤ := (membershipComplexity_eq_top_iff W).2 h

#print axioms AlgebraicComputationTree
#print axioms Program.Evaluates.unique
#print axioms Solves
#print axioms complexity
#print axioms complexity_spec
#print axioms membershipComplexity
#print axioms membershipComplexity_spec
#print axioms membershipComplexity_eq_top_iff

end Cslib.Algorithms.Lean.Geometry
