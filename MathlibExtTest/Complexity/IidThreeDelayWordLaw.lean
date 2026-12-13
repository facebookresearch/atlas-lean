/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IidThreeDelayWordLaw
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Compare every triple of actual output bits on the 32 hidden five-bit
-- streams. Holding the oldest bit fixed separates the two mechanisms.
example :
    let count := fun (a b c : ℕ) (word : Fin 32) (pat : Fin 8) => ∏ i ∈ range 3,
      let want := pat.val.testBit i
      (if word.val.testBit (i+2)=want then a else 0)+(if word.val.testBit (i+1)=want then b else 0)+
        (if word.val.testBit i=want then c else 0)
    (∀ pat,∑ word,count 1 5 6 word pat=∑ word,count 2 7 3 word pat) ∧
      (∑ word : Fin 32,if word.val.testBit 0 then count 1 5 6 word 7 else 0)≠
        ∑ word : Fin 32,if word.val.testBit 0 then count 2 7 3 word 7 else 0 := by
  intro count; constructor
  · intro pat; fin_cases pat <;> decide
  · decide
