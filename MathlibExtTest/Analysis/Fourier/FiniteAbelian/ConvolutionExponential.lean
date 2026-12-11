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

-- Column translation matters away from the origin: zero generator gives the original character.
example (j : ZMod 3) (χ : AddChar (ZMod 3) ℂ) :
    dftFun (fun i => NormedSpace.exp (Matrix.circulant (fun _ : ZMod 3 => (0 : ℂ))) i j) χ =
      χ j := by
  rw [dft_exp_circulant_col]
  simp [dftFun]
