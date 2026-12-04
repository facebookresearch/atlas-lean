/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.KummerExactnessEtale

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

#check @AlgebraicGeometry.Spec_map_appTop_apply
#check @MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.powerMap_app_apply
#check @MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.multiplicativePresheaf_map_apply
#check @MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.isLocallySurjective_powerMap
#check @MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.epi_powerMap
#check @MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.kummerExactness_of_isUnit

-- The abelian structure in the statement is Mathlib's sheaf category instance.
example (X : Scheme.{0}) : (inferInstance : Abelian (Coefficients X)) = sheafIsAbelian := rfl

-- The Kummer sequence for squares is short exact on a scheme where `2` is invertible.
example (X : Scheme.{0}) (G : MultiplicativeNormalization X) (h2 : IsUnit (2 : Γ(X, ⊤))) :
    (kummerSequence X G 2).ShortExact :=
  (kummerExactness_of_isUnit X G (l := 2) (by exact_mod_cast h2)).shortExact
