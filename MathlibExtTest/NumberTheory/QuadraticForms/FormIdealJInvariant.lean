/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.FormIdealJInvariant

open Complex PeriodPair BinaryQuadraticForm

open scoped UpperHalfPlane

#check @coe_eq_of_root
#check @lattice_ofTau_eq_inv_smul
#check @isProperIdeal_ofTau_of_root
#check @jInvariant_eq_jFunction_of_root
#check @jFunction_root_eq_jInvariant
#check @existsUnique_reduced_of_isProperIdeal

/-- The root of `x² + y²` in the upper half-plane is `(0 + i √4) / 2`. -/
example : ((UpperHalfPlane.I : ℍ) : ℂ) =
    (-((0 : ℤ) : ℂ) + I * (Real.sqrt |((-4 : ℤ) : ℝ)| : ℂ)) / (2 * ((1 : ℤ) : ℂ)) :=
  coe_eq_of_root (a := 1) (b := 0) (c := 1) (by norm_num) (by norm_num [discrim]) (by norm_num)
    (by simp)

/-- For the form `x² + y²` and its root `i`, the `j`-invariant of every period pair with periods
`1` and `(0 + i √4) / 2` is `j(i)`. -/
example (L : PeriodPair) (h1 : L.ω₁ = (1 : ℤ))
    (h2 : L.ω₂ = (-((0 : ℤ) : ℂ) + I * (Real.sqrt |((-4 : ℤ) : ℝ)| : ℂ)) / 2) :
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = WLight.jFunction UpperHalfPlane.I :=
  jInvariant_eq_jFunction_of_root (a := 1) (b := 0) (c := 1) (D := -4) (by norm_num)
    (by norm_num [discrim]) (by norm_num) (by simp) h1 h2

/-- The lattice `ℤ + ℤi` is a proper ideal of the order of discriminant `-4`. -/
example {𝒪 : Subring ℂ}
    (h𝒪 : (𝒪 : Set ℂ) =
      {z | ∃ m n : ℤ, z = m + n * (((-4 : ℤ) + I * (Real.sqrt |((-4 : ℤ) : ℝ)| : ℂ)) / 2)}) :
    (ofTau UpperHalfPlane.I UpperHalfPlane.I.im_pos.ne').IsProperIdeal 𝒪 :=
  isProperIdeal_ofTau_of_root (a := 1) (b := 0) (c := 1) (by norm_num) (by norm_num)
    (by norm_num [discrim]) (by norm_num) h𝒪 (by simp)

#print axioms coe_eq_of_root
#print axioms lattice_ofTau_eq_inv_smul
#print axioms isProperIdeal_ofTau_of_root
#print axioms jInvariant_eq_jFunction_of_root
#print axioms jFunction_root_eq_jInvariant
#print axioms existsUnique_reduced_of_isProperIdeal
