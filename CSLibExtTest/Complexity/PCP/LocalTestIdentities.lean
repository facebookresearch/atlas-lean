/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.LocalTestIdentities

/-!
# Tests for the local test identities

The BLR test reads three positions per seed, a uniform seed of eight values carries three bits,
and the identities apply to the BLR test on the three-dimensional cube.
-/

open LocalTestWanted

namespace CSLibExtTest.Complexity.PCP.LocalTestIdentities

example (n : ℕ) (r : BooleanCube.BoolCube n × BooleanCube.BoolCube n) :
    ((blrLocalTest n).queryTrace r).length = 3 := by
  rw [length_queryTrace, Fintype.card_fin]

example : uniformSeedInformation (Fin 8) = Real.logb 2 8 := by
  rw [uniformSeedInformation_eq, Fintype.card_fin]
  norm_num

example (π : BooleanCube.BoolCube 3 → Bool) :
    (blrLocalTest 3).acceptanceProb π =
      BooleanCube.blrAcceptProb (fun x => BooleanCube.cubeVal (π x)) :=
  local_test_wanted.{0, 0, 0, 0}.2 3 π

end CSLibExtTest.Complexity.PCP.LocalTestIdentities
