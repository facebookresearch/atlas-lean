/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineExposureSplit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Set

example (x : ℝ) (hx : x∈Ioo (1:ℝ) 2) :
    let L := fun t : ℝ => (t+1)*(log (t+1)-log t)+(7-t)*(log (7-t)-log (4-t))
    L x<max (L 1) (L 2) := by
  intro L; have z := (affine_exposure_split 4 8 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by intro y hy; obtain ⟨a,b⟩ := hy; constructor <;> linarith)).2.2
    (by norm_num) x hx
  convert z using 1 <;> dsimp only [L] <;> norm_num; ring_nf

example (x : ℝ) (hx : x∈Icc (1:ℝ) 2) :
    (2*x)*(log (2*x)-log x)+(8-2*x)*(log (8-2*x)-log (4-x))=8*log 2 := by
  have z := (affine_exposure_split 4 8 2 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by intro y hy; obtain ⟨a,b⟩ := hy; constructor <;> linarith)).2.1 (by norm_num) x hx
  simpa using z
