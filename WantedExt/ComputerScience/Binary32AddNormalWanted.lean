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
# Rounding of core binary32 addition in the normal range

This is a proof target for the operation of Lean's bit model, not a hardware conformance claim.
The format and operation are specified by `Format.binary32` and `Float32.Model.add` in Lean 4.36.0,
`Init/Data/Float/Model/Format/Basic.lean` and `Init/Data/Float/Model/Float32.lean`.
-/

namespace Float32.Model

open Cslib.Algorithms.Lean.FloatingPoint (fl)

/-- **Binary32 addition rounds the exact sum in the normal range.** Suppose finite core binary32
encodings $a,b$ represent rationals $x,y$; they may be subnormal encodings or signed zeros. If
$2^{-126} \le |x+y| \le (2^{24}-1)2^{104}$, then core binary32 addition represents $x+y$ rounded
to 24 significant bits, to nearest with ties to even. The bounds apply to the exact sum. -/
public theorem_wanted toRat?_add (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x + y|)
    (hhi : |x + y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.add a b).toRat? = some (fl 24 (x + y))

end Float32.Model
