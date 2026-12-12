/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RelativePrecisionPriorInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t x y z : ℝ) (pt : 0<t) (px : 0<x) (py : 0<y) (pz : 0<z) (unit : x+y+z=1)
    (a : x=t*(y+z)) (b : y=t*(4*x+2*z)) (c : z=t*(4*x+2*y)) :
    t=1/4 ∧ x=1/5 ∧ y=2/5 ∧ z=2/5 := by
  have h := relative_precision_prior_inverse 1 1 4 2 4 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have fit := (h.2 t x y z).mp ⟨pt,px,py,pz,unit,by linarith only [a],b,c⟩
  obtain ⟨r,_,uniq⟩ := h.1
  have eq : t=1/4 := (uniq t ⟨pt,fit.2.1⟩).trans (uniq (1/4) (by norm_num)).symm
  rw [eq] at fit; norm_num at fit; exact ⟨eq,fit⟩
