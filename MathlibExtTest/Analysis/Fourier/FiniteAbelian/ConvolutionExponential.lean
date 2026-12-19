/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.FiniteAbelian.ConvolutionExponential
import Mathlib.Data.ZMod.Basic

/-! Tests for convolution exponential Fourier coordinates. -/

open FiniteFourier MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

-- The exponent-two theorem needs no bound on the size of a rate. Use a genuine binary jump kernel.
example (t : ℝ) (χ : AddChar (ZMod 2) ℂ) :
    let q := fun x : ZMod 2 => if x = 0 then -t else t
    let p := fun i => NormedSpace.exp (Matrix.circulant (fun x => (q x : ℂ))) i 0
    0 < (dftFun p χ).re := by
  dsimp only
  have h := (hadamard_conjugation (G := ZMod 2) (by decide) (fun x => if x = 0 then -t else t)).1 χ
  rw [h, Complex.ofReal_re]
  exact Real.exp_pos _

-- For a binary edge, its off-diagonal transition probability is (1 - exp (-2t)) / 2.
example (t : ℝ) :
    let q := fun x : ZMod 2 => if x = 0 then -(t : ℂ) else (t : ℂ)
    NormedSpace.exp (Matrix.circulant q) 1 0 = (1 - (Real.exp (-2 * t) : ℂ)) / 2 := by
  let q := fun x : ZMod 2 => if x = 0 then -(t : ℂ) else (t : ℂ)
  let p := fun i => NormedSpace.exp (Matrix.circulant q) i 0
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let sign : AddChar (ZMod 2) ℂ :=
    { toFun := fun x => if x = 0 then 1 else -1
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;>
          simp [show (1 : ZMod 2) + 1 = 0 by decide] }
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have dim₂ (v : ZMod 2 → ℂ) (χ : AddChar (ZMod 2) ℂ) : dftFun v χ = v 0 + χ 1 * v 1 := by
    rw [dftFun, hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp
  have hf (χ : AddChar (ZMod 2) ℂ) : p 0 + χ 1 * p 1 = Complex.exp (-t + χ 1 * t) := by
    simpa only [p, dim₂, q, ite_true, ite_eq_right (one_ne_zero : (1 : ZMod 2) ≠ 0),
      AddChar.map_zero_eq_one, mul_one] using dft_exp_circulant_col q 0 χ
  have h₀ : p 0 + p 1 = 1 := by simpa using hf 0
  have h₁ : p 0 - p 1 = Complex.exp (-2 * (t : ℂ)) := by
    have h := hf sign
    have hneg : sign 1 = -1 := by simp [sign]
    rw [hneg, neg_one_mul, neg_one_mul, ← sub_eq_add_neg] at h
    convert h using 2
    ring
  change p 1 = _
  rw [Complex.ofReal_exp]
  push_cast
  linear_combination (h₀ - h₁) / 2

-- Column translation matters away from the origin: zero generator gives the original character.
example (j : ZMod 3) (χ : AddChar (ZMod 3) ℂ) :
    dftFun (fun i => NormedSpace.exp (Matrix.circulant (fun _ : ZMod 3 => (0 : ℂ))) i j) χ =
      χ j := by
  rw [dft_exp_circulant_col]
  simp [dftFun]
