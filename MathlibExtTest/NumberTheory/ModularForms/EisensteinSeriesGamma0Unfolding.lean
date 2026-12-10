/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Unfolding

open UpperHalfPlane MetaMathlibExt

#check @integral_gammaFundamentalSet_mul_eisensteinSeriesGamma0

-- The normalized pairs: `(-3, 2)` and `(3, -2)` give `(3, -2)`; `(0, -1)` gives `(0, 1)`.
example : normPair (-3, 2) = (3, -2) := by decide
example : normPair (3, -2) = (3, -2) := by decide
example : normPair (0, -1) = (0, 1) := by decide
example : normPair (0, 0) = (0, 0) := by decide

-- `E_N(z, s)` is a sum over the cosets of `Γ∞` in `Γ₀(N)`.
example (z : ℍ) : eisensteinSeriesGamma0 4 z 2 =
    ∑' r : ModularGroup.GammaInfCosets (CongruenceSubgroup.Gamma0 4),
      ((((r.out : CongruenceSubgroup.Gamma0 4) : Matrix.SpecialLinearGroup (Fin 2) ℤ) • z).im :
        ℂ) ^ (2 : ℂ) :=
  eisensteinSeriesGamma0_eq_tsum_im_cpow 4 z (by norm_num)
