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

Checks for the ring-operation FFT clauses.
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

end Cslib.Algorithms.Lean.TimeM
