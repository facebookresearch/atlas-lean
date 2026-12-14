/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyChaseUnique

/-!
# Tests for uniqueness of the result of the chase for inclusion dependencies

The infinite chase of `{R(a, b)}` under `R[2] ⊆ R[1]` rules out a finite chase sequence, and its
result is the least closed set of atoms containing the start.
-/

open Cslib.Databases Cslib.Databases.INDChase Cslib.Databases.INDChase.InfiniteExample

namespace CSLibExtTest.Databases.InclusionDependencyChaseUniqueTests

example : ¬ Nonempty (FiniteChaseSequence {ind} start) := fun h =>
  ((chase_unique_result (Set.finite_singleton ind) (fun σ hσ => by
      rw [Set.mem_singleton_iff.mp hσ]; exact infiniteChaseSequence.arity_pos ind rfl)
    start).1.1 h) ⟨infiniteChaseSequence⟩

example : IsLeast {X | atomsOf start ⊆ X ∧ IsClosed {ind} X} infiniteChaseSequence.result :=
  (chase_unique_result (Set.finite_singleton ind) (fun σ hσ => by
      rw [Set.mem_singleton_iff.mp hσ]; exact infiniteChaseSequence.arity_pos ind rfl)
    start).2.2.2.2 infiniteChaseSequence

end CSLibExtTest.Databases.InclusionDependencyChaseUniqueTests
