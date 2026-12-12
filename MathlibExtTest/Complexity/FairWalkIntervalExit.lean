/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FairWalkIntervalExit
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := fair_walk_interval_exit 5 (2 : Fin 6)
example := fair_walk_interval_exit 0 (0 : Fin 1)
