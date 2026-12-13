/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourSiteFlippedArcGainFiber
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Average over the twelve actual uniformly placed arcs. Use integer
-- gain numerators in common fourths, and length tickets out of eight.
-- All proper subset parities agree; the four-way parity separates.
example :
    let probe := fun (m : Fin 3 → ℤ) (g : Fin 4 → ℤ) (mask : ℕ) => ∑ len,∑ start : Fin 4,
      m len*∏ i : Fin 4,if mask.testBit i.val then
        (if (i-start).val≤len.val then -(g i) else g i) else 1
    let A := probe ![3,2,3] ![2,2,2,2]; let B := probe ![2,4,2] ![1,1,2,2]
    (∀ k : Fin 15,A k.val=B k.val) ∧ A 15≠B 15 := by
  intro probe A B; constructor
  · intro k; fin_cases k <;> decide
  · decide
