/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TrimmedTripleSpanComplement
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate each possible triple and trim the actual extrema. Distinct
-- positive ticket rosters need genuinely different trimming probabilities.
example :
    let mid := fun (i j k : ℕ) => i+j+k-min i (min j k)-max i (max j k)
    let trim := fun (p : Fin 3 → ℕ) (w : ℕ) (h : ℕ) => ∑ i,∑ j,∑ k,p i*p j*p k*
      ((if max i.val (max j.val k.val)-mid i.val j.val k.val=h then w else 0)+
       (if mid i.val j.val k.val-min i.val (min j.val k.val)=h then 54-w else 0))
    let p : Fin 3 → ℕ := ![1,7,10]; let q : Fin 3 → ℕ := ![2,11,5]
    (∀ h : Fin 3,trim p 31 h.val=trim q 3 h.val) ∧ trim p 54 2≠trim q 54 2 := by
  intro mid trim p q; constructor
  · intro j; fin_cases j <;> decide
  · decide
