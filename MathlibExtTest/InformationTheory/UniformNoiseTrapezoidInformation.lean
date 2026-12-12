/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformNoiseTrapezoidInformation
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- A uniform input of width one in independent uniform noise of width two
-- has one quarter nat of information; the output entropy alone is larger.
example : let f := fun x : ℝ => min (min x 1) (3-x)/2
    (∫ x in (0:ℝ)..3,negMulLog (f x))-log 2=1/4 := by
  intro f
  have h := (uniform_noise_trapezoid_information 1 2 (by norm_num) (by norm_num)).2.2
  norm_num [f] at h ⊢; exact h
