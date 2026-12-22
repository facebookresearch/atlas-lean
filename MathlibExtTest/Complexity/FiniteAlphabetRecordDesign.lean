/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteAlphabetRecordDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    t^2*(1-t)≤4/27 ∧ (t^2*(1-t)=4/27 ↔ t=2/3) := by
  have h := (finite_alphabet_record_design 1).2 1 (fun _ => t) (fun _ _ => ht)
  norm_num at h; simpa using h
