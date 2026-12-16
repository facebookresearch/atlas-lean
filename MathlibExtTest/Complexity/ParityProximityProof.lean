/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityProximityProof

open MathlibExt.Complexity.ParityProximity Finset
open scoped BigOperators

-- At length one the auxiliary proof is empty and the only consistency check reads the input.
example (w : Fin 1 → ZMod 2) (hw : w 0 = 1) : ∃ a : Fin 0 → ZMod 2,
    ∀ i : Fin 1, Fin.snoc (α := fun _ => ZMod 2) a 1 i =
      Fin.cons (α := fun _ => ZMod 2) 0 a i + w i :=
  (oddParity_proximity_test w).1 (by simpa using hw)
