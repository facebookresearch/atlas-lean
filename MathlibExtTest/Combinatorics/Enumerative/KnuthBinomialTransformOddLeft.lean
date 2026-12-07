/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOddLeft

/-! # Regression for Adegoke's alternating transform at odd indices -/

open Finset MetaMathlibExt

-- For k = 2, 3 take p(k) = k - 1. The polynomial (1 + t) + (1 + t)^2 is 2 + 3*t + t^2.
private def oddLeftCoeffs (k : ℕ) : ℂ :=
  match k with
  | 0 => 2
  | 1 => 3
  | _ => 1

private noncomputable def oddLeftExampleLhs : ℂ :=
  ∑ k ∈ Icc 0 2, oddLeftCoeffs k * (-1) ^ k / 2 ^ k *
    gammaBinom (2 * k + 0) ((2 * k + 0) / 2) * (gammaBinom (k + 0) (0 / 2))⁻¹

private noncomputable def oddLeftExampleRhs : ℂ :=
  ∑ k ∈ Icc ((2 + 2) / 2) ((3 + 1) / 2),
    (-1 : ℂ) ^ (2 * k - 1 - 1) * 1 / 2 ^ (2 * k - 1 - 1) *
      gammaBinom ((2 * k - 1 - 1 : ℕ) : ℂ) (((2 * k - 1 - 1 : ℕ) : ℂ) / 2) *
      (gammaBinom ((((2 * k - 1 - 1 : ℕ) : ℂ) + 0) / 2) (0 / 2))⁻¹

example : oddLeftExampleLhs = 1 / 2 ∧ oddLeftExampleRhs = 1 / 2 := by
  have h00 : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  have h10 : gammaBinom 1 0 = 1 := by simpa using gammaBinom_natCast 1 0
  have h20 : gammaBinom 2 0 = 1 := by simpa using gammaBinom_natCast 2 0
  have h21 : gammaBinom 2 1 = 2 := by simpa [Nat.choose] using gammaBinom_natCast 2 1
  have h42 : gammaBinom 4 2 = 6 := by simpa [Nat.choose] using gammaBinom_natCast 4 2
  constructor
  · -- The signed weights at v = 0 give 2 - 3 + 6/4 = 1/2.
    rw [oddLeftExampleLhs, show Icc (0 : ℕ) 2 = {0, 1, 2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num [oddLeftCoeffs, h00, h10, h20, h21, h42]
  · -- The odd endpoint 3 is the only contributing index: its exponent 2 gives 2/4.
    rw [oddLeftExampleRhs, show Icc ((2 + 2) / 2 : ℕ) ((3 + 1) / 2) = {2} by decide,
      sum_singleton]
    norm_num [h10, h21]

example : oddLeftExampleLhs = oddLeftExampleRhs := by
  apply sum_gammaBinom_of_binomial_poly_identity_p_odd 2 3 0 2
    (fun _ => 1) oddLeftCoeffs (fun k => k - 1) id
  · intro t
    rw [show Icc (2 : ℕ) 3 = {2, 3} by decide, show Icc (0 : ℕ) 2 = {0, 1, 2} by decide]
    norm_num [oddLeftCoeffs, Finset.sum_insert]
    ring
  · intro j hj
    have hb := mem_Icc.mp hj
    have h : j = 1 := by omega
    subst j
    exact odd_one
  · intro j _
    simpa only [Nat.add_sub_cancel] using even_two_mul j
  · norm_num
