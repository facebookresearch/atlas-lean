/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OeisA001818RootPermanent
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.OeisA001818Wanted

-- Order four distinguishes the signed-exponent formula from natural subtraction.
example : Matrix.permanent (fun i j : Fin 4 => if i = j then (1 : ℂ) else
    (1 + Complex.I ^ (i.val - j.val : ℤ)) / (1 - Complex.I ^ (i.val - j.val : ℤ))) = 9 := by
  have h := conjecture1_holds 2 (by decide) Complex.I Complex.isPrimitiveRoot_I
  simpa only [show a 2 = 9 by decide, Nat.cast_ofNat] using h
