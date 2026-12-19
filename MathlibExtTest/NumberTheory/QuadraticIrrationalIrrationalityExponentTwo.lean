/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticIrrationalIrrationalityExponentTwo

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example (x : ℝ) (hi : IsIntegral ℚ x) (h : (minpoly ℚ x).natDegree = 2) :
    ¬ LiouvilleWith 3 x := by
  intro L; have E := L.le_irrationalityExponent
  rw [quadratic_irrational_irrationality_exponent_two x ⟨hi,h⟩] at E; norm_num at E
