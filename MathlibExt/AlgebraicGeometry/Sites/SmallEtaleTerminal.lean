/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Terminal objects on the small étale site

The identity étale object is terminal by the native
`MorphismProperty.Over.mkIdTerminal` construction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Étale identity morphisms provide the property witness required by the native terminal
object construction in the small étale category. -/
instance etaleContainsIdentities :
    MorphismProperty.ContainsIdentities (@AlgebraicGeometry.Etale.{u}) where
  id_mem Y := inferInstanceAs (AlgebraicGeometry.Etale (𝟙 Y))

end AlgebraicGeometry.Scheme

noncomputable section

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

/-- The literal identity étale object is terminal by the native over-category construction. -/
def identityEtaleIsTerminal :
    CategoryTheory.Limits.IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) X

end AlgebraicGeometry.Scheme.DerivedSections
