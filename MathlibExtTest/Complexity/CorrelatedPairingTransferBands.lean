/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CorrelatedPairingTransferBands
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Build the four count polynomials from actual joint binary ticket
-- tables (total 14400 per pair). Transfers 5 and 62 in units of
-- 1/120 are on different feasible components. At 30 the proposed
-- joint success already exceeds the first bit's marginal supply.
example :
    let bits := fun (x y t : ℕ) (k : Fin 3) => let p := (x+t)*(y-t)
      if k=0 then 14400+p-120*(x+y) else if k=1 then (120*x-p)+(120*y-p) else p
    let count := fun x y z w t (d : ℕ) => ∑ i : Fin 3,∑ j : Fin 3,
      if i.val+j.val=d then bits x y t i*bits z w t j else 0
    ((∀ d : Fin 5,count 30 96 32 100 5 d.val=count 30 100 32 96 5 d.val) ∧
      (∀ d : Fin 5,count 30 96 32 100 62 d.val=count 30 100 32 96 62 d.val)) ∧
      (30+30)*(100-30)>120*30 := by decide
