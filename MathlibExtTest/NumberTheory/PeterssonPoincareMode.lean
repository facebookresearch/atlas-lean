/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PeterssonPoincareMode

open MeasureTheory UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm Real

-- Weight twelve, first Fourier mode: the unnormalized constant is 10!/(4π)^11.
example (F : CuspForm (Gamma0 1) 12) :
    let q := fun z : ℍ => Function.Periodic.qParam 1 z
    let P := fun z : ℍ => ∑' r : GammaInfCosets (Gamma0 1),
      (q ∣[(12 : ℤ)] ((r.out : Gamma0 1) : SL(2, ℤ))) z
    (∫ z in gammaFundamentalSet (Gamma0 1), UpperHalfPlane.petersson 12 P F z) =
      (Nat.factorial 10 : ℂ) / (4 * π : ℂ) ^ 11 * (qExpansion 1 F).coeff 1 := by
  dsimp only
  simpa only [pow_one, Nat.cast_one, mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] using
    (CuspForm.petersson_poincare_positive_mode_coefficient 4 1 (by decide) F).2.2

#print axioms CuspForm.petersson_poincare_positive_mode_coefficient
