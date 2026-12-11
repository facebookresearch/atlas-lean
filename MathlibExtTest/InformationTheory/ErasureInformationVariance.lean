/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureInformationVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open scoped BigOperators ENNReal
open InformationTheory

example (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    let p := PMF.uniformFintype Bool
    let W := erasureChannel (α := Bool) ε hε
    let Q := p.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let I := ∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * i x y
    (∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2) =
      ε.toReal * (1 - ε.toReal) * (Real.log 2)^2 := by
  let p := PMF.uniformFintype Bool
  have hw (x : Bool) : (p x).toReal = (2 : ℝ)⁻¹ := by
    norm_num [p, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hL (x : Bool) : selfInformationNatsZeroExtension p x = Real.log 2 := by
    simp [selfInformationNatsZeroExtension, hw, Real.log_inv]
  have hH : shannonEntropyNats p = Real.log 2 := by
    rw [shannonEntropyNats_eq_sum_mul_selfInformation, Fintype.sum_bool]
    simp only [hw, hL]
    ring
  have h := erasure_information_variance p ε hε
  refine h.2.2.2.trans ?_
  rw [h.2.2.1]
  simp only [hL, hH, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_bool, hw]
  ring
