/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointerPrefetchRounds
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (k : ℕ) (start : Fin 8) (table : Bool × Fin 8 → Fin 8) :=
  (pointer_prefetch_rounds k 3 start table).2.1
