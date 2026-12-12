/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExceptionalBitPanelFits
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Set

example :
    let y := fun x : ℝ => (1/8)/x^2
    let fit := fun x : ℝ => x∈Ioo (0:ℝ) 1 ∧ y x∈Ioo (0:ℝ) 1 ∧ x≠y x ∧ (1-x)^2*(1-y x)=1/16
    (∃! x,fit x ∧ x<y x) ∧ (∃! x,fit x ∧ y x<x) := by
  intro y fit
  have both := (exceptional_bit_panel_fits 0 (1/2) (1/16) (by constructor <;> norm_num)
    (by norm_num)).2 (by norm_num)
  norm_num [fit,y] at both ⊢; exact both

example : ¬∃ x : ℝ,x∈Ioo (0:ℝ) 1 ∧ (1/8)/x^2∈Ioo (0:ℝ) 1 ∧
    x≠(1/8)/x^2 ∧ (1-x)^2*(1-(1/8)/x^2)=1/8 := by
  intro h; have no := (exceptional_bit_panel_fits 0 (1/2) (1/8) (by constructor <;> norm_num)
    (by norm_num)).1.mp (by norm_num at *; exact h); norm_num at no
