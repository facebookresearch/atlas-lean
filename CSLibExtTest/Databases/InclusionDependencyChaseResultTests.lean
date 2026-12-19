/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyChaseResult

/-!
# Tests for the result of the chase for inclusion dependencies

The infinite chase of `{R(a, b)}` under `R[2] ⊆ R[1]` has a result satisfying the dependency.
-/

open Cslib.Databases Cslib.Databases.INDChase Cslib.Databases.INDChase.InfiniteExample

namespace CSLibExtTest.Databases.InclusionDependencyChaseResultTests

example : HoldsIn ind infiniteChaseSequence.result :=
  holdsIn_chase_result.2 infiniteChaseSequence ind (Set.mem_singleton ind)

end CSLibExtTest.Databases.InclusionDependencyChaseResultTests
