/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedNominationRepairHistograms
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Build the final joint table cell by cell for two binary models. The
-- original Bernoulli laws and the common replacement laws differ, but
-- not even observing the complete repaired table separates the models.
example :
    let law := fun (p : ℚ) (i : Bool) => if i then p else 1-p
    let table := fun (p r k : ℚ) (a b : Bool) => ∑ i,∑ j,law p i*law p j*
      (if i=j then (if a=i ∧ b=i then 1 else 0) else
        (if a=i ∧ b=j then k else 0)+(if a=b then (1-k)*law r a else 0))
    (∀ a b,table (2/5) (1/2) (1/2) a b=table (1/2) (3/26) (12/25) a b) := by
  intro law table a b; cases a <;> cases b <;> norm_num [law,table,Fintype.sum_bool]
