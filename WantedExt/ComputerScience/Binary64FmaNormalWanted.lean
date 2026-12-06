/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Init.Data.Float.Model.Float
public import Mathlib.Data.Rat.Floor

namespace Float.Model

open Cslib.Algorithms.Lean.FloatingPoint (fl)

/-- Exact rational interpretation of a finite binary64 encoding, including either signed zero. -/
@[expose] public def Represents (a : Float.Model) (x : ℚ) : Prop :=
  match a.unpack with
  | .notANumber | .infinity _ => False
  | .zero _ => x = 0
  | .finite s m e _ => x = (s.apply m : ℚ) * 2 ^ e

/-- **Binary64 fused multiply-add rounds the exact result once in the normal range.**
Let finite core binary64 encodings `a`, `b`, and `c` represent rationals `x`, `y`, and `z`.
The inputs may be subnormal or either signed zero. If
`2^(-1022) ≤ |x * y + z| ≤ (2^53 - 1) * 2^971`, then `Float.Model.fma a b c` represents
`fl 53 (x * y + z)`: rounding the exact result once to 53 significant bits, to nearest
with ties to even. The product `x * y` is not rounded separately and has no range restriction.
The inclusive bounds are the smallest normal and largest finite binary64 values.
Subnormal or overflowing results, infinities, NaNs, and other rounding modes are outside
this statement.

Sources: Lean v4.36.0, `Float.Model.fma` in `Init/Data/Float/Model/Float.lean`, and
IEEE Std 754-2019, `fusedMultiplyAdd`. This concerns Lean's core bit model, not hardware
conformance. -/
public theorem_wanted represents_fma (a b c : Float.Model) (x y z : ℚ)
    (ha : Represents a x) (hb : Represents b y) (hc : Represents c z)
    (hlo : (2 : ℚ) ^ (-1022 : ℤ) ≤ |x * y + z|)
    (hhi : |x * y + z| ≤ (2 ^ (53 : ℕ) - 1) * (2 : ℚ) ^ (971 : ℤ)) :
    Represents (Float.Model.fma a b c) (fl 53 (x * y + z))

end Float.Model
