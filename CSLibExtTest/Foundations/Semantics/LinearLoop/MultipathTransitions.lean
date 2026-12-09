/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.MultipathTransitions

/-!
# Tests for multipath transitions

The empty loop has no rational or integer transitions, and the theorem's two characterizations
agree with that.
-/

namespace CSLibExtTest.Foundations.Semantics.LinearLoop.MultipathTransitions

open Cslib.Semantics.LinearLoop

example (x x' : Fin 1 → ℚ) : ¬ ∃ P ∈ ([] : List (LinearConstraintPath 1)),
    Sum.elim x x' ∈ P.transitionPolyhedron := by
  simp

example (x x' : Fin 1 → ℚ) : ¬ RationalStep ([] : List (LinearConstraintPath 1)) x x' := by
  rw [((mlc_mem_transitionPolyhedron_iff []).1 x x').1]
  simp

example (z z' : Fin 1 → ℤ) : ¬ IntegerStep ([] : List (LinearConstraintPath 1)) z z' := by
  rw [((mlc_mem_transitionPolyhedron_iff []).2 z z').2]
  simp

end CSLibExtTest.Foundations.Semantics.LinearLoop.MultipathTransitions
