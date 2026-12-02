/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Init.Data.Float.Model.Float32
public import Mathlib.Data.Rat.Defs

/-!
# Exact values in Lean's binary32 model

Decode the core model's unpacked sign, significand and exponent as a rational. This includes
subnormal values and identifies both signed zeros with rational zero. It describes the value
represented by an encoding, not the implementation of any hardware operation.
-/

namespace Float32.Model

/-- The exact rational value of a binary32 encoding, with no value assigned to NaN or infinity. -/
public def toRat? (f : Float32.Model) : Option ℚ :=
  match f.unpack with
  | .notANumber | .infinity _ => none
  | .zero _ => some 0
  | .finite s m e _ => some ((s.apply m : ℚ) * 2 ^ e)

/-- The exact rational value is zero for either signed zero, the signed significand times $2^e$
for a nonzero finite encoding with unpacked exponent $e$, and absent for nonfinite encodings. -/
public theorem toRat?_eq (f : Float32.Model) :
    f.toRat? = match f.unpack with
      | .notANumber | .infinity _ => none
      | .zero _ => some 0
      | .finite s m e _ => some ((s.apply m : ℚ) * 2 ^ e) := by
  cases h : f.unpack <;> simp only [toRat?, h]

end Float32.Model
