/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedBankSingletonGlobalFlip
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Draw the assignments of four independent signs explicitly, then
-- enumerate the no-flip, whole-word and four single-site masks. The
-- A set baseline bit is positive. The bank means differ in both experiments.
example :
    let tickets := fun (a b A B : ℕ) (n : Fin 16) => ∏ j : Fin 4,
      if j.val<2 then (if n.val.testBit j.val then a else b) else (if n.val.testBit j.val then A else B)
    let hit := fun (a b A B all single total mask : ℕ) => ∑ n : Fin 16,∑ j : Fin 6,
      let perturb := if j.val=0 then 0 else if j.val=1 then 15 else 2^(j.val-2)
      let weight := if j.val=0 then total-all-4*single else if j.val=1 then all else single
      let negative : ℕ := ∑ i : Fin 4,if mask.testBit i.val && (n.val.testBit i.val == perturb.testBit i.val) then 1 else 0
      if negative%2=0 then tickets a b A B n*weight else 0
    let same := fun k => hit 5 1 5 3 5 1 12 k*(8*3^2*6^2)=hit 2 1 5 1 3 1 8 k*(12*6^2*8^2)
    same 1 ∧ same 4 ∧ same 5 ∧ same 7 ∧ ¬same 13 := by decide
