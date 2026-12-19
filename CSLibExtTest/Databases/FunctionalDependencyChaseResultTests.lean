/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyChaseResult

/-!
# Tests for the result of the chase for functional dependencies

The final atom set of a successful chase sequence admits no further step, and the unique chase
result, when it is an atom set, satisfies each dependency.
-/

open Cslib.Databases Cslib.Databases.FDChase

namespace CSLibExtTest.Databases.FunctionalDependencyChaseResultTests

variable {S : RelationalSchema} {C V : Type*} [LinearOrder V]
  {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

example (s : Sequence deps I) (J : AtomSet S C V) (hJ : s.outcome = some J) :
    ¬ ∃ p, Step deps J p :=
  (no_step_iff deps J).2 (holdsIn_of_successful.1 s J hJ)

example (h : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome) (J : AtomSet S C V)
    (hJ : result h = some J) (R : S.Name) (f : FD (S.Attr R)) (hf : f ∈ deps R) :
    f.HoldsIn (J.val R) :=
  holdsIn_of_successful.2 h J hJ R f hf

end CSLibExtTest.Databases.FunctionalDependencyChaseResultTests
