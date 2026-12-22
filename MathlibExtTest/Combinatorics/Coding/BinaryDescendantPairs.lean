/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.BinaryDescendantPairs

open BinaryDescendant Finset

-- Four distinct labels. Each coordinate is the indicator of one of the six two-label sets.
private def E (a : Fin 4) (i : Fin 6) : Bool :=
  decide (a ∈ (![({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] i))
private def xs : List (Fin 4) := [0, 1, 2, 3]
private def r := majority E 0 1 2

-- The separation premise is not vacuous. The same received word admits exactly the triangle;
-- no singleton hits it, while the actual deterministic output meets every edge.
example : Separates E xs.toFinset ∧
    family E xs.toFinset r = {{0, 1}, {0, 2}, {1, 2}} ∧ decode E xs r = {0, 1} ∧
    (∀ a : Fin 4, ∃ P ∈ family E xs.toFinset r, a ∉ P) ∧
    (∀ P ∈ family E xs.toFinset r, ((decode E xs r) ∩ P).Nonempty) := by decide

-- An all-zero response is not possible from any pair: its own pair column would be one.
example : family E xs.toFinset (fun _ ↦ false) = ∅ ∧ decode E xs (fun _ ↦ false) = ∅ := by decide

-- Odd pair distance three: the guaranteed radius is the floor (one), not a radius covering both.
example : let enc (b : Bool) (_ : Fin 3) := b
    let w : Fin 3 → Bool := ![true, false, false]
    Desc enc false true w ∧ hammingDist w (enc false) = 1 ∧ hammingDist w (enc true) = 2 ∧
      (univ.filter (fun b ↦ hammingDist w (enc b) ≤ hammingDist (enc false) (enc true) / 2)) =
        {false} := by decide
