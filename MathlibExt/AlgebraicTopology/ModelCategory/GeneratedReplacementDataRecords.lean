/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedReplacementConstruction
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData

/-!
# Replacement records of generated functorial replacement data

A `GeneratedFunctorialReplacements.Data` record bundles both functorial factorizations with the
cofibrant and fibrant replacements they determine. Forgetting the factorizations gives the separate
`CofibrantReplacementData` and `FibrantReplacementData` records used by the derived tensor and
internal-Hom constructions. For data built from two factorizations, these are the records of the
replacement factory applied to the same factorizations.

The converse direction is not available: a bare replacement record does not determine the
functorial factorization records stored in `GeneratedFunctorialReplacements.Data`.
-/

@[expose] public section

noncomputable section

universe vC uC

open CategoryTheory CategoryTheory.Limits MorphismProperty

namespace HomotopicalAlgebra.GeneratedFunctorialReplacements.Data

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

/-- The cofibrant replacement record of generated replacement data. -/
@[simps]
def toCofibrantReplacementData (d : Data (C := C)) : CofibrantReplacementData (C := C) where
  Q := d.Q
  q := d.q
  q_cofibrant := d.q_cofibrant
  q_trivialFibration := d.q_trivialFibration

/-- The fibrant replacement record of generated replacement data. -/
@[simps]
def toFibrantReplacementData (d : Data (C := C)) : FibrantReplacementData (C := C) where
  R := d.R
  r := d.r
  r_fibrant := d.r_fibrant
  r_trivialCofibration := d.r_trivialCofibration

variable (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
  (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

/-- From two factorizations, the cofibrant record is the replacement factory's record. -/
theorem replacementsOfFactors_toCofibrantReplacementData :
    (replacementsOfFactors Fc Ff).toCofibrantReplacementData =
      CofibrantReplacementData.ofFunctorialFactorization Fc :=
  rfl

/-- From two factorizations, the fibrant record is the replacement factory's record. -/
theorem replacementsOfFactors_toFibrantReplacementData :
    (replacementsOfFactors Fc Ff).toFibrantReplacementData =
      FibrantReplacementData.ofFunctorialFactorization Ff :=
  rfl

end HomotopicalAlgebra.GeneratedFunctorialReplacements.Data
