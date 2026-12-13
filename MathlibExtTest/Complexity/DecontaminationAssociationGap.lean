/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DecontaminationAssociationGap
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A fixed pair of observed positive tables supports all three inferred
-- signs. On one group the association is positive, then negative, then
-- positive again; the other group remains positively associated throughout.
example :
    let table := fun (x : ℚ) (s u : Bool) =>
      let a : ℚ := if s then 1 else -1; let b : ℚ := if u then 1 else -1
      (1+a*x/40-b*x/40+a*b*(6-5*x)/1600)/4
    let det := fun x => table x true true*table x false false-table x true false*table x false true
    0<det 1 ∧ det (5/2)<0 ∧ 0<det 4 ∧ 0<det (-1) ∧ 0<det (-5/2) ∧ 0<det (-4) ∧
      ∀ s u,(7/10)*table (5/2) s u+(3/10)*table (-5/2) s u=table 1 s u := by
  intro table det; norm_num [det,table]
