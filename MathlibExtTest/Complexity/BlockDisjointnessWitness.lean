/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlockDisjointnessWitness
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {R L : Type} [Fintype R] [Nonempty R] [Fintype L] (site : R → Fin 3 → Fin 8)
    (leaf : L → R → (Fin 3 → Fin 8 → Bool) → Bool) :=
  block_disjointness_witness 3 8 site leaf (1/64) (by norm_num)
