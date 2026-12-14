/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Encoding group knapsack as exponent equations

Keep the ordered powers and append the inverse of the target. The resulting word evaluates to
one exactly when the original powers evaluate to the target. For a finite family of instances,
tagging each variable with its instance supplies a single assignment without tying together the
exponents of different instances.
-/

@[expose] public section

namespace GroupKnapsack

variable {G ι : Type*} [Group G] {n m : ℕ}

/-- Encode a target equation on the given variables by appending the inverse of its target. -/
def knapsackEquation (bases : Fin n → G) (target : G) (label : Fin n → ι) :
    List (ExponentFactor G ι) :=
  (List.ofFn fun i => ExponentFactor.pow (bases i) (label i)) ++ [.const target⁻¹]

/-- With the same assignment, the exponent equation holds exactly when the ordered powers
multiply to the target. This does not assume that the variable labels are distinct. -/
theorem eval_knapsackEquation_iff (bases : Fin n → G) (target : G)
    (label : Fin n → ι) (x : ι → ℕ) :
    ((knapsackEquation bases target label).map (ExponentFactor.eval x)).prod = 1 ↔
      (List.ofFn fun i => bases i ^ x (label i)).prod = target := by
  suffices h : (List.ofFn fun i => bases i ^ x (label i)).prod * target⁻¹ = 1 ↔
      (List.ofFn fun i => bases i ^ x (label i)).prod = target by
    simpa [knapsackEquation, List.map_ofFn, Function.comp_def, ExponentFactor.eval] using h
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (fun z : G => z * target) h
  · intro h
    simp [h]

/-- A natural-exponent knapsack instance is equivalent to a singleton exponent system
with one variable per input position. -/
theorem natSolvable_iff_singleton_equation (bases : Fin n → G) (target : G) :
    NatSolvable bases target ↔
      ExponentSystemSolvable [knapsackEquation bases target id] := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro equation he
    obtain rfl := List.mem_singleton.mp he
    exact (eval_knapsackEquation_iff bases target id x).mpr hx
  · rintro ⟨x, hx⟩
    exact ⟨x, (eval_knapsackEquation_iff bases target id x).mp (hx _ (by simp))⟩

/-- A finite family is encoded as a system with one equation per instance. The variable's
instance tag keeps assignments independent, even when instances share bases. -/
def knapsackEquations (arity : Fin m → ℕ) (bases : (j : Fin m) → Fin (arity j) → G)
    (targets : Fin m → G) : List (List (ExponentFactor G (Σ j : Fin m, Fin (arity j)))) :=
  List.ofFn fun j =>
    knapsackEquation (bases j) (targets j) (fun i => (⟨j, i⟩ : Σ k : Fin m, Fin (arity k)))

/-- The system with tagged variables is solvable if and only if every member of the finite
family is individually solvable. No common arity or common assignment is required. -/
theorem exponentSystemSolvable_knapsackEquations_iff (arity : Fin m → ℕ)
    (bases : (j : Fin m) → Fin (arity j) → G) (targets : Fin m → G) :
    ExponentSystemSolvable (knapsackEquations arity bases targets) ↔
      ∀ j, NatSolvable (bases j) (targets j) := by
  constructor
  · rintro ⟨x, hx⟩ j
    have he : knapsackEquation (bases j) (targets j)
        (fun i => (⟨j, i⟩ : Σ k : Fin m, Fin (arity k))) ∈
        knapsackEquations arity bases targets := by
      unfold knapsackEquations
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    exact ⟨fun i => x ⟨j, i⟩, (eval_knapsackEquation_iff _ _ _ x).mp (hx _ he)⟩
  · intro h
    let x (p : Σ j : Fin m, Fin (arity j)) := (h p.1).choose p.2
    refine ⟨x, ?_⟩
    intro equation he
    unfold knapsackEquations at he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact (eval_knapsackEquation_iff _ _ _ x).mpr (h j).choose_spec

end GroupKnapsack
