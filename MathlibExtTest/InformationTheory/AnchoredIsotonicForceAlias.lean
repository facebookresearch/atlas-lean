/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnchoredIsotonicForceAlias
import Mathlib.Tactic

open InformationTheory

-- At weights 1,2,1, distinct collapsed triples (1,3,1) and (3,2,3)
-- cannot be distinguished by any choice of the pinned middle level.
example (t : ℝ) : 2*(t-3)-max 0 (1-t)+max 0 (t-1)=
    2*(t-2)-max 0 (3-t)+max 0 (t-3) := by
  have h := (anchored_isotonic_force_alias 1 2 (by norm_num) (by norm_num) 1 3 1 3 2 3).mpr
    (Or.inr (by norm_num)) t
  simpa using h
