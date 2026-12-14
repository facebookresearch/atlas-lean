/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SemilinearInvariantProblem
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Tests for the semilinear invariant problem

On the real line, the half-space $z_0 \ge 1$ has the strict half-space $-z_0 > -1$ as its
complement, so the complement is semilinear; a Boolean combination of the two descriptions is
semilinear through the equivalence of the two descriptions; the empty conjunction is the whole
space and the empty disjunction is empty.

The instance with the $1 \times 1$ identity matrix and $x = y = 1$ is a reach instance, so it has
no separating invariant.
-/

namespace CSLibExtTest.ComputerScience.SemilinearInvariantProblem

open Cslib.SemilinearInvariant

/-- The half-space `z₀ ≥ 1` of `ℝ¹`. -/
def geOne : HalfSpace 1 := ⟨fun _ => 1, 1, false⟩

theorem geOne_hasAlgebraicCoeffs : geOne.HasAlgebraicCoeffs :=
  ⟨fun _ => isAlgebraic_one, isAlgebraic_one⟩

example : (fun _ => (0 : ℝ)) ∈ geOne.compl.carrier := by
  rw [HalfSpace.carrier_compl]
  simp [geOne, HalfSpace.carrier]

example : (fun _ => (1 : ℝ)) ∉ geOne.compl.carrier := by
  rw [HalfSpace.carrier_compl]
  simp [geOne, HalfSpace.carrier, dotProduct]

example : geOne.compl.strict = true := rfl

example : IsSemilinear geOne.carrierᶜ := by
  rw [← HalfSpace.carrier_compl]
  exact isSemilinear_carrier geOne_hasAlgebraicCoeffs.compl

example : IsSemilinear (LinFormula.or (.atom geOne) (.not (.atom geOne))).solutions :=
  (isSemilinear_iff_isBooleanSemilinear _).2
    ⟨.or (.atom geOne) (.not (.atom geOne)),
      ⟨geOne_hasAlgebraicCoeffs, geOne_hasAlgebraicCoeffs⟩, rfl⟩

example : (LinFormula.or (.atom geOne) (.not (.atom geOne))).solutions = Set.univ := by
  simp [LinFormula.solutions]

example : (LinFormula.conj ([] : List (HalfSpace 1))).solutions = Set.univ := by
  simp [LinFormula.solutions_conj]

example : (LinFormula.disj ([] : List (LinFormula 1))).solutions = ∅ := by
  simp [LinFormula.solutions_disj]

example : IsBooleanSemilinear (geOne.carrier ∩ geOne.carrierᶜ) :=
  (isSemilinear_iff_isBooleanSemilinear _).1
    ((isSemilinear_carrier geOne_hasAlgebraicCoeffs).inter
      (HalfSpace.carrier_compl geOne ▸ isSemilinear_carrier geOne_hasAlgebraicCoeffs.compl))

/-- The instance with the `1 × 1` identity matrix and `x = y = 1`. -/
def identityInstance : Instance 1 1 where
  A _ := 1
  x _ := 1
  y _ := 1
  algebraic_A _ p q := by
    rw [Subsingleton.elim p q, Matrix.one_apply_eq]
    exact isAlgebraic_one
  algebraic_x _ := isAlgebraic_one
  algebraic_y _ := isAlgebraic_one

theorem identityInstance_isReach : identityInstance.IsReach :=
  ⟨1, Subsemigroup.subset_closure ⟨0, rfl⟩, by simp [identityInstance]⟩

example : ¬ HasSeparatingInvariant identityInstance := fun h =>
  isSemilinear_iff_isBooleanSemilinear_and_not_isReach.2 1 1 identityInstance h
    identityInstance_isReach

end CSLibExtTest.ComputerScience.SemilinearInvariantProblem
