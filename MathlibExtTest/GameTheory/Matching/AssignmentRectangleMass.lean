/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AssignmentRectangleMass
import Mathlib.Tactic

open MathlibExt.GameTheory.AssignmentRectangleMass

-- Two of three rows and columns have one common unit on the diagonal.
example : (∑ i ∈ ({0, 1} : Finset (Fin 3)), ∑ j ∈ ({1, 2} : Finset (Fin 3)),
    if i=j then (1 : ℝ) else 0) = 1 := by norm_num; decide
