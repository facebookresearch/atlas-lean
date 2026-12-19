/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedSquareDiagonalSurvey
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Two distinct 40-ticket rosters. Enumerate corner choices via weights,
-- checking the repeated-pair adjacency and opposition classes directly.
example :
    let pattern := fun (p : Fin 4 → ℕ) => (∑ i,(p i)^3,
      ∑ i,(p i)^2*(p (i+1)+p (i+3)),∑ i,(p i)^2*p (i+2))
    let p : Fin 4 → ℕ := ![11,17,9,3]; let q : Fin 4 → ℕ := ![15,15,5,5]
    pattern p=pattern q ∧ (∑ i,(p i)^4)≠∑ i,(q i)^4 := by decide
