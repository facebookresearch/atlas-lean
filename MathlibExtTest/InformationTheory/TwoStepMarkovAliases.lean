/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoStepMarkovAliases
import Mathlib.Tactic

open InformationTheory Real

-- Subsampling cannot distinguish persistence 3/4 from persistence 1/4 here;
-- there is no third one-step kernel with the same two-step observations.
example : let f := fun a b x : ℝ => (1-x)*a+x*(1-b)
    ∀ a b, (f a b (f a b 0)=3/8 ∧ 1-f a b (f a b 1)=3/8) ↔
      (a,b)=((1/4:ℝ),1/4) ∨ (a,b)=((3/4:ℝ),3/4) := by
  intro f a b
  have h := (two_step_markov_aliases (3/8) (3/8) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 a b
  have sq : sqrt (1-(3/8:ℝ)-3/8)=1/2 := by norm_num [Real.sqrt_div]
  rw [sq] at h; norm_num [f] at h ⊢; exact h
