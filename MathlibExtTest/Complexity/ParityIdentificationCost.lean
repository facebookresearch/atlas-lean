/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityIdentificationCost

open MathlibExt.Complexity.ParityLearning Finset
open scoped BigOperators

-- In four dimensions, three adaptive queries cannot identify every parity.
example : ¬ ∃ (ask : List (ZMod 2) → Fin 4 → ZMod 2)
    (decode : (Fin 3 → ZMod 2) → Fin 4 → ZMod 2), ∀ a, decode (parityAnswers ask a 3) = a :=
  fun h => (by decide : ¬4 ≤ 3) ((exact_parity_query_count 4 3).mp h)
