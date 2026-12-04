/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremFourOne

open MetaMathlibExt.DeligneSerre41

-- `frobPoly` commutes with ring homomorphisms.
example (a e : ℤ) : (MetaMathlibExt.UniformBoundModL.frobPoly a e).map (Int.castRingHom ℚ) =
    MetaMathlibExt.UniformBoundModL.frobPoly (a : ℚ) e := by
  simpa using frobPoly_map (Int.castRingHom ℚ) a e
