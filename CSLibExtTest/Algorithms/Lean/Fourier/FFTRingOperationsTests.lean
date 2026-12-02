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

-- The same values from the theorems.
example : (fftR 3 (2 : ZMod 17) x3).time = 55 := by
  have h := fftR_time_add_one 3 (2 : ZMod 17) x3
  simp at h
  omega

example : (fft 3 (2 : ZMod 17) x3).time = (fftR 3 2 x3).time + 120 := by
  simpa using fft_time_eq_fftR_time_add 3 (2 : ZMod 17) x3

example : (fftR 1 (16 : ZMod 17) x1).time ≤ (fft 1 16 x1).time :=
  fftR_time_le_fft_time 1 16 x1

example : (fftR 1 (16 : ZMod 17) x1).time ≤ 6 := fftR_time_le 1 16 x1

-- A pass of four butterflies costs `16`; its last twiddle advance computes `2 ^ 4 = 16`, which
-- `fftR` discards, and is charged.
example : (fftButterfliesR (2 : ZMod 17) (⟨#[1, 2, 3, 4], rfl⟩ : Vector (ZMod 17) 4)
    ⟨#[5, 6, 7, 8], rfl⟩ (Vector.replicate (4 * 2) 0)).time = 16 := by decide
example : (fftButterfliesR (2 : ZMod 17) (⟨#[1, 2, 3, 4], rfl⟩ : Vector (ZMod 17) 4)
    ⟨#[5, 6, 7, 8], rfl⟩ (Vector.replicate (4 * 2) 0)).ret.1 = 16 := by decide

/-! ### Forms of the count -/

-- The subtraction forms, at every `d`.
example {R : Type*} [CommRing R] (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fft d omega xs).time - (fftR d omega xs).time = 5 * d * 2 ^ d := by
  have h := fft_time_eq_fftR_time_add d omega xs
  omega

example {R : Type*} [CommRing R] (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fftR d omega xs).time = (2 * d + 1) * 2 ^ d - 1 :=
  Nat.eq_sub_of_add_eq (fftR_time_add_one d omega xs)

-- At `d = 0` the bound forces no operations; with constant `2` it fails at `d = 1`.
example {R : Type*} [CommRing R] (omega : R) (xs : Vector R (2 ^ 0)) :
    (fftR 0 omega xs).time = 0 := by
  simpa using fftR_time_le 0 omega xs

example : ¬ (fftR 1 (16 : ZMod 17) x1).time ≤ 2 * 2 ^ 1 * 1 := by decide

/-! ### Several depths, by compiled evaluation -/

private def checkDepths : IO Unit := do
  for d in List.range 9 do
    let xs : Vector (ZMod 17) (2 ^ d) := Vector.ofFn fun i => ((i.val * 7 + 3 : Nat) : ZMod 17)
    for w in ([0, 2, 3, 4, 16] : List Nat) do
      let a := fftR d (w : ZMod 17) xs
      let b := fft d (w : ZMod 17) xs
      unless a.ret == b.ret do
        throw (IO.userError s!"returned vectors differ at d = {d}, omega = {w}")
      unless a.time + 1 == (2 * d + 1) * 2 ^ d do
        throw (IO.userError s!"wrong ring-operation count at d = {d}")
      unless b.time == a.time + 5 * d * 2 ^ d do
        throw (IO.userError s!"wrong remainder at d = {d}")

#eval checkDepths

#print axioms fftR_ret
#print axioms fftR_time_add_one
#print axioms fft_time_eq_fftR_time_add
#print axioms fftR_time_le_fft_time
#print axioms fftR_time_le

end Cslib.Algorithms.Lean.TimeM
