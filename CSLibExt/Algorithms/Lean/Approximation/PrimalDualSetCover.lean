/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Primal–dual weighted set cover

A run starts with no chosen sets and zero dual weights. Each step picks an uncovered
item and a minimum-slack set containing it. The step adds the set's slack to the dual
weight of that item and selects the set. Zero slack is allowed, and the adjustment is
nonnegative when the current dual weights are feasible. The run relation covers every
permitted choice and does not assume feasibility or a cost bound as an invariant.

See D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press (2011), §7.1, Algorithm 7.1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

open scoped BigOperators

/-- An indexed family of finite sets with real weights. Distinct indices may name the
same set and may have different weights. -/
structure Problem (E J : Type*) where
  family : J → Finset E
  weight : J → ℝ

/-- The chosen set indices and the current dual weight of each element. -/
structure State (E J : Type*) where
  chosen : Finset J
  dual : E → ℝ

/-- No sets have been chosen, and every dual weight is zero. -/
def State.initial {E J : Type*} : State E J := ⟨∅, fun _ => 0⟩

namespace Problem

variable {E J : Type*} [DecidableEq E] [DecidableEq J] (p : Problem E J)

/-- An element lies in at least one chosen set. -/
def Covered (I : Finset J) (i : E) : Prop := ∃ j ∈ I, i ∈ p.family j

/-- The selected indices cover the ground set. -/
def Covers (I : Finset J) : Prop := ∀ i, p.Covered I i

/-- The gap between a set's weight and the dual weights of its elements. -/
noncomputable def slack (y : E → ℝ) (j : J) : ℝ := p.weight j - ∑ i ∈ p.family j, y i

/-- Each dual weight is nonnegative and each set has nonnegative slack. -/
def DualFeasible (y : E → ℝ) : Prop := (∀ i, 0 ≤ y i) ∧ ∀ j, 0 ≤ p.slack y j

/-- An uncovered element and a set containing it of minimum slack among all such sets. -/
def Admissible (s : State E J) (i : E) (j : J) : Prop :=
  ¬p.Covered s.chosen i ∧ i ∈ p.family j ∧
    ∀ l, i ∈ p.family l → p.slack s.dual j ≤ p.slack s.dual l

/-- Select the set and add its slack to the chosen element's dual weight, leaving the
other dual weights unchanged. -/
noncomputable def advance (s : State E J) (i : E) (j : J) : State E J :=
  ⟨insert j s.chosen, Function.update s.dual i (s.dual i + p.slack s.dual j)⟩

/-- One admissible iteration of the primal–dual algorithm. -/
def Step (s t : State E J) : Prop := ∃ i j, p.Admissible s i j ∧ t = p.advance s i j

/-- A state reached after exactly the given number of iterations from the empty cover. -/
inductive Run : ℕ → State E J → Prop where
  | initial : Run 0 State.initial
  | step {k s t} : Run k s → p.Step s t → Run (k + 1) t

/-- The weight of the chosen sets, counted once per selected index. -/
noncomputable def cost (I : Finset J) : ℝ := ∑ j ∈ I, p.weight j

variable [Fintype E] [Fintype J]

/-- The maximum number of sets containing any one element. -/
def frequency : ℕ := Finset.univ.sup fun i : E =>
  (Finset.univ.filter (fun j => i ∈ p.family j)).card

/-- The objective value of the dual weights. -/
noncomputable def dualValue (y : E → ℝ) : ℝ := ∑ i, y i

/-- Nonnegative coefficients for the sets, whose sum over the sets containing each
element is at least one. -/
def FractionalCover (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i : E, 1 ≤ ∑ j with i ∈ p.family j, x j

/-- The real infimum of the objective values of feasible fractional covers. -/
noncomputable def relaxationValue : ℝ :=
  sInf {v | ∃ x : J → ℝ, p.FractionalCover x ∧ v = ∑ j, p.weight j * x j}

/-- The real infimum of the weights of feasible integral covers. -/
noncomputable def optimum : ℝ := sInf {v | ∃ I : Finset J, p.Covers I ∧ v = p.cost I}

end Problem
end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
