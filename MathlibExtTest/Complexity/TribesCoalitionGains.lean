/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TribesCoalitionGains
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (S : Fin 3 → Finset (Fin 2)) :=
  (tribes_coalition_gains S).2.2.2.2 5 (by decide)
