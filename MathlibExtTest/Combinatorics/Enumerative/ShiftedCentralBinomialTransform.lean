/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ShiftedCentralBinomialTransform
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- The two ordinary expansions of 1 + t give one term on the left and two on the right.
private theorem translated (t : ℂ) : ∑ k ∈ Icc (1 : ℕ) 1, (1 : ℂ) * (1 + t) ^ k =
    ∑ k ∈ Icc (0 : ℕ) 1, (1 : ℂ) * t ^ k := by
  rw [← Nat.range_succ_eq_Icc_zero]; simp [sum_range_succ]

example (u v : ℂ) (hv : -1 < v.re) (h₀ : -1 < (2 * u + v).re)
    (h₁ : -1 < (2 * (u - 1) + v).re) :
    (∑ k ∈ Icc (1 : ℕ) 1, (1 : ℂ) * 2 ^ (2 * k) *
      gammaBinom (2 * (u - k) + v) ((2 * (u - k) + v) / 2) *
      (gammaBinom (u - k + v) (v / 2))⁻¹) =
    (gammaBinom v (v / 2))⁻¹ * ∑ k ∈ Icc (0 : ℕ) 1,
      (1 : ℂ) * gammaBinom (2 * (u - k) + v) ((2 * (u - k) + v) / 2) *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (u + v) ((2 * k + v) / 2))⁻¹ := by
  apply sum_gammaBinom_shift_of_binomial_poly_identity 1 1 0 1 (fun _ => 1) (fun _ => 1)
    id id translated u v hv
  · intro j hj; have he : j = 1 := by have := mem_Icc.mp hj; omega
    simpa only [he, id_eq, Nat.cast_one] using h₁
  · intro j hj; have he : j = 0 ∨ j = 1 := by have := mem_Icc.mp hj; omega
    rcases he with rfl | rfl <;> simp_all

-- With u = 0 and v = 2, the shifted first factor has degree zero. Evaluate the
-- resulting left and right expressions independently, not by the transform.
example : (4 : ℂ) * gammaBinom 0 0 * (gammaBinom 1 1)⁻¹ = 4 ∧
    (gammaBinom 2 1)⁻¹ * (gammaBinom 2 1 * gammaBinom 2 1 * (gammaBinom 2 1)⁻¹ +
      gammaBinom 0 0 * gammaBinom 4 2 * (gammaBinom 2 2)⁻¹) = 4 := by
  norm_num [show gammaBinom 0 0 = 1 by simpa using gammaBinom_natCast 0 0,
    show gammaBinom 1 1 = 1 by simpa using gammaBinom_natCast 1 1,
    show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 2 2 = 1 by simpa using gammaBinom_natCast 2 2,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2]
