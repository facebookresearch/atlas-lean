/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OppositeScanReserveCompletion
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Sum the eight initial outcome probabilities, crediting the retry
-- only to the first failed label. The first model retries end failures
-- with certainty, the second retries middle failures with certainty.
example :
    let bern := fun (z : ℚ) (b : Bool) => if b then z else 1-z
    let prob := fun p q r (i j k : Bool) => bern p i*bern q j*bern r k
    let complete := fun p q r (x y z : ℚ) => ∑ i,∑ j,∑ k,
      prob p q r i j k*(if i && j && k then 1 else if !i && j && k then x else
        if i && !j && k then y else if i && j && !k then z else 0)
    let rescue := fun p q r (x y z : ℚ) =>
      (∑ i,∑ j,∑ k,prob p q r i j k*(if !i then x else 0),
        ∑ i,∑ j,∑ k,prob p q r i j k*(if i && !j then y else 0),
        ∑ i,∑ j,∑ k,prob p q r i j k*(if i && j && !k then z else 0))
    rescue (3/4) (1/3) (3/4) 1 (1/4) 1=rescue (3/8) (2/3) (3/8) (2/5) 1 (2/5) ∧
      complete (3/4) (1/3) (3/4) 1 (1/4) 1=13/32 ∧
        complete (3/8) (2/3) (3/8) (2/5) 1 (2/5)=17/64 := by norm_num [Fintype.sum_bool]
