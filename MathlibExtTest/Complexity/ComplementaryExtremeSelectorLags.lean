/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ComplementaryExtremeSelectorLags
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the two direction states and the transition over one or
-- two panels. All-success and any-success panel bins are counted in
-- units of 2^n equally likely bit strings.
example :
    let prob := fun (n : ℕ) (b : Bool) => if b then (1:ℚ)/2^n else 1-1/2^n
    let go := fun (s : ℚ) (a b : Bool) => if a=b then (1+s)/2 else (1-s)/2
    let mean := fun n => ∑ b,prob n b/2
    let one := fun n s => ∑ a,∑ b,(prob n a/2)*go s a b*prob n b
    let two := fun n s => ∑ a,∑ b,∑ c,(prob n a/2)*go s a b*go s b c*prob n c
    mean 2=mean 3 ∧ one 2 (9/16)=one 3 (1/4) ∧ two 2 (9/16)≠two 3 (1/4) := by
  norm_num [Fintype.sum_bool]
