/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Fourier.FFT.RingOperations
public import Mathlib.Data.ZMod.Basic
public meta import CSLibExt.Algorithms.Lean.Fourier.FFT.RingOperations
public meta import Cslib.Algorithms.Lean.TimeM
public meta import Mathlib.Data.ZMod.Basic

/-!
# Ring operations of the radix-two FFT: tests

Over `ZMod 17` at `d = 0, 1, 3`: the ring-operation FFT returns the vector of the FFT, for the
roots `16` and `2` (where it is the DFT) and for `3`, `4` and `0` (where it is not); it performs
`0`, `5` and `55` ring operations against the charges `0`, `15` and `175` of the FFT, and the
remainders `0`, `10` and `120` are `5 * d * 2 ^ d`. A pass of four butterflies costs `16`, so its
last twiddle advance, whose value is discarded, is charged: without it, or without the squarings,
`d = 3` would give `48`. The bound `3 * 2 ^ d * d` holds at `d = 0`; with constant `2` it fails at
`d = 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

#check @fftButterflyR
#check @fftButterfliesR
#check @fftR
#check @fftR_ret
#check @fftR_time_add_one
#check @fft_time_eq_fftR_time_add
#check @fftR_time_le_fft_time
#check @fftR_time_le

private def x0 : Vector (ZMod 17) (2 ^ 0) := ⟨#[7], rfl⟩
private def x1 : Vector (ZMod 17) (2 ^ 1) := ⟨#[1, 2], rfl⟩
private def x3 : Vector (ZMod 17) (2 ^ 3) := ⟨#[1, 2, 3, 4, 5, 6, 7, 8], rfl⟩

/-! ### Returned vectors -/

-- `d = 0` returns its input; `16 = -1` and `2` (with `2 ^ 4 = -1`) give the DFTs. Vector
-- equalities are checked by the kernel (`decide +kernel`), which needs no heartbeat budget.
example : (fftR 0 (5 : ZMod 17) x0).ret = ⟨#[7], rfl⟩ := by decide +kernel
example : (fftR 1 (16 : ZMod 17) x1).ret = ⟨#[3, 16], rfl⟩ := by decide +kernel
example : (fftR 3 (2 : ZMod 17) x3).ret = ⟨#[2, 8, 14, 6, 13, 3, 12, 1], rfl⟩ := by decide +kernel

-- The vector of the FFT, by evaluation and by `fftR_ret`.
example : (fftR 0 (5 : ZMod 17) x0).ret = (fft 0 5 x0).ret := by decide +kernel
example : (fftR 1 (16 : ZMod 17) x1).ret = (fft 1 16 x1).ret := by decide +kernel
example : (fftR 3 (2 : ZMod 17) x3).ret = (fft 3 2 x3).ret := by decide +kernel
example : (fftR 3 (2 : ZMod 17) x3).ret = (fft 3 2 x3).ret := fftR_ret 3 2 x3

-- No root condition: `3 ^ 4 = 13`, `4 ^ 4 = 1` and `0` are not half-turn roots, the outputs are
-- not the DFTs (at `3` the DFT is `[2, 5, 1, 9, 12, 13, 3, 5]`), and `fftR` still returns them.
example : (fftR 3 (3 : ZMod 17) x3).ret = ⟨#[2, 10, 11, 12, 13, 12, 15, 1], rfl⟩ := by
  decide +kernel
example : (fftR 3 (3 : ZMod 17) x3).ret = (fft 3 3 x3).ret := by decide +kernel
example : (fftR 3 (4 : ZMod 17) x3).ret = (fft 3 4 x3).ret := by decide +kernel
example : (fftR 3 (0 : ZMod 17) x3).ret = (fft 3 0 x3).ret := by decide +kernel
example : (fftR 3 (3 : ZMod 17) x3).ret ≠ ⟨#[2, 5, 1, 9, 12, 13, 3, 5], rfl⟩ := by decide +kernel

/-! ### Counts -/

-- Ring operations at `d = 0, 1, 3`, by evaluation.
example : (fftR 0 (5 : ZMod 17) x0).time = 0 := by decide
example : (fftR 1 (16 : ZMod 17) x1).time = 5 := by decide
example : (fftR 3 (2 : ZMod 17) x3).time = 55 := by decide
example : (fftR 3 (3 : ZMod 17) x3).time = 55 := by decide

-- The charges of the FFT at `d = 0, 1, 3`, and the remainders `5 * d * 2 ^ d`.
example : (fft 0 (5 : ZMod 17) x0).time = 0 := by decide
example : (fft 1 (16 : ZMod 17) x1).time = 15 := by decide
example : (fft 3 (2 : ZMod 17) x3).time = 175 := by decide
example : (fft 1 (16 : ZMod 17) x1).time - (fftR 1 16 x1).time = 10 := by decide
example : (fft 3 (2 : ZMod 17) x3).time - (fftR 3 2 x3).time = 120 := by decide

-- A pass of four butterflies costs `16`; its last twiddle advance computes `2 ^ 4 = 16`, which
-- `fftR` discards, and is charged.
example : (fftButterfliesR (2 : ZMod 17) (⟨#[1, 2, 3, 4], rfl⟩ : Vector (ZMod 17) 4)
    ⟨#[5, 6, 7, 8], rfl⟩ (Vector.replicate (4 * 2) 0)).time = 16 := by decide
example : (fftButterfliesR (2 : ZMod 17) (⟨#[1, 2, 3, 4], rfl⟩ : Vector (ZMod 17) 4)
    ⟨#[5, 6, 7, 8], rfl⟩ (Vector.replicate (4 * 2) 0)).ret.1 = 16 := by decide

end Cslib.Algorithms.Lean.TimeM
