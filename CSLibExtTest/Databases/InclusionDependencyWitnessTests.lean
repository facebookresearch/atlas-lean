/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyWitness

/-!
# Tests for implication of inclusion dependencies via compact witnesses

The collapse keeps the variables of the seed and sends fresh variables to the placeholder; and a
witness certifies that the result of any chase sequence of the seed satisfies the dependency.
-/

open Cslib.Databases Cslib.Databases.INDChase

namespace CSLibExtTest.Databases.InclusionDependencyWitnessTests

variable {S : RelationalSchema}

example {A : Type*} (a : A) : collapse (S := S) (.input (.inr a) : Term S Empty A) = some a := rfl

example (deps : Set (IND S)) (σ : IND S) (s : InfiniteChaseSequence deps (seed σ))
    (l : List (Atom S (Option (S.Attr σ.source)))) (hl : IsWitness deps σ l) :
    HoldsIn σ s.result :=
  ((holdsIn_iff_exists_witness deps σ).2 s).2 ⟨l, hl⟩

example (deps : Set (IND S)) (σ : IND S) (s : FiniteChaseSequence deps (seed σ))
    (h : HoldsIn σ s.result) : ∃ l, IsWitness deps σ l :=
  ((holdsIn_iff_exists_witness deps σ).1 s).1 h

end CSLibExtTest.Databases.InclusionDependencyWitnessTests
