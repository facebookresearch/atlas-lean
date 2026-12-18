/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothWordCount

open MetaMathlibExt

-- A word of length one is forced to be [1]; no adjacency condition applies.
example : restrictedSmoothWords 1 = {![1]} := by
  apply Finset.ext
  intro w
  simp [mem_restrictedSmoothWords_iff, funext_iff, Fin.forall_fin_succ]
  omega

-- For length three the first step is forced up; all three next steps are allowed.
private theorem restrictedSmoothWords_three :
    restrictedSmoothWords 3 = {![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} := by
  apply Finset.ext
  intro w
  simp [mem_restrictedSmoothWords_iff, funext_iff, Fin.forall_fin_succ]
  omega

example : (restrictedSmoothWords 3).card = 3 := by
  rw [restrictedSmoothWords_three]
  decide

example : (restrictedSmoothWords 3).card = trinomialCoefficient 2 2 :=
  card_restrictedSmoothWords 3 (by decide)
