/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.HierarchyStrictness

/-!
# Tests for strictness of the arithmetical hierarchy

The `n = 0` case gives a recursively enumerable set that is not
computable; the `n = 1` case shows `Σ₂` does not collapse to `Σ₁`.
-/

open Cslib.HierarchyStrictnessWanted Cslib.Decidability

namespace CSLibExtTest.TheoryOfComputation.HierarchyStrictness

example : ∃ P : ℕ → Prop, REPred P ∧ ¬ ComputablePred P := by
  obtain ⟨P, hP, hnP⟩ := hierarchy_strict 0
  exact ⟨P, sigma_one_eq_re.1 hP, hnP⟩

example : ¬ ∀ P : ℕ → Prop, IsSigma 2 P → IsSigma 1 P := by
  intro h
  obtain ⟨P, hP, hnP⟩ := hierarchy_strict 1
  exact hnP (h P hP)

end CSLibExtTest.TheoryOfComputation.HierarchyStrictness
