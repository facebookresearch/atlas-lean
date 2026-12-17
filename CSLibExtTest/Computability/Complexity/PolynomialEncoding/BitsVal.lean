/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BitsVal

/-!
# Tests of the values of bit strings

Little-endian bit strings have a value, and stripping the high zeros gives the canonical numeral.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled

-- `101₂ = 5` and a high zero does not change the value.
example : bitsVal [true, false, true] = 5 := by decide

example : bitsVal [true, false, true, false] = 5 := by decide

example : canonF [true, false, true, false, false] = [true, false, true] := by decide

example (l : List Bool) : canonF l = Computability.encodeNat (bitsVal l) := canonF_eq l

example (n : ℕ) : IsCanon (Computability.encodeNat n) := isCanon_encodeNat n
