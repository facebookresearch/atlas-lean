/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicReportIdentification
import Mathlib.Tactic

open Finset InformationTheory

-- A three-class symmetric reporting cycle recovers the initial retained mass from
-- reports 5,4,3. Forward recursion gives 5-a, a-1 and 4-a, so closure forces a=2.
example (a : ℝ) :
    let y := fun i : ℕ => if i=0 then (5:ℝ) else if i=1 then 4 else 3
    let R : ℕ → ℝ := Nat.rec a (fun i z => y i-z)
    R 3=a ↔ a=2 := by
  intro y R
  have h := (cyclic_report_identification 2 (fun _ => 1) (by intro; norm_num)).2.2.1 y a
    (by norm_num [prod_range_succ])
  change 3-(4-(5-a))=a ↔ a=2
  change 3-1*(4-1*(5-1*a))=a ↔
    a=(3-1*(4-1*(5-1*0)))/(1-∏ _ ∈ range 3,(-1:ℝ)) at h
  norm_num [prod_range_succ] at h; exact h
