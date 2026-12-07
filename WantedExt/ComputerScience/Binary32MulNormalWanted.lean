/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Data.Rat.Floor
public import MathlibExt.Data.Float.Model32

/-!
# Rounding of core binary32 multiplication in the normal range

This is a proof target for the operation of Lean's bit model, not a hardware conformance claim.
In Lean 4.36.0, `Float32.Model.mul` unpacks its inputs, uses `UnpackedFloat.mul` with
`Format.binary32`, and packs the result. For two nonzero finite inputs, the unpacked operation
rounds their exact signed significand product, with the sum of their unpacked exponents.
See `Init/Data/Float/Model/Float32.lean` and `Unpacked/Operations/Mul.lean` in the same directory.
-/

namespace Float32.Model

open Cslib.Algorithms.Lean.FloatingPoint (fl)

/-- **Binary32 multiplication rounds the exact product in the normal range.** Suppose finite
core binary32 encodings $a,b$ represent rationals $x,y$. The inputs need not be normal.
If $2^{-126} \le |xy| \le (2^{24}-1)2^{104}$, core binary32 multiplication represents $xy$
rounded to 24 significant bits, to nearest with ties to even. Both bounds concern the exact
product and are inclusive. -/
public theorem_wanted toRat?_mul (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x * y|)
    (hhi : |x * y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.mul a b).toRat? = some (fl 24 (x * y))

end Float32.Model
