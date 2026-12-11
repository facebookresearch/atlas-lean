/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NeighborTestValue
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open LocalTestWanted
example (T : LocalTest Bool Bool Unit (Fin 3)) (v : Bool → Fin 2 → Fin 4)
    (move : Bool → Fin 2 → Bool → Bool) (ans : Fin 4 → Bool → Bool) :=
  (neighbor_test_value 3 T v move ans).1
