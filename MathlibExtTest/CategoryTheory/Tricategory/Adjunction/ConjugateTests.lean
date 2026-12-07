/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Adjunction.Conjugate

/-!
# Conjugate isomorphisms tests

Representative pin for the neutral conjugate isomorphisms: one application of
`unitorConjIso` to generic 2-cells. The remaining conjugate
isomorphisms are proved in production
(`MathlibExt/CategoryTheory/Tricategory/Adjunction/Conjugate.lean`) and counted
as implicit tests. No terminal-only tests.
-/

namespace CategoryTheory.Tricategory.Adjunction.ConjugateTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.TricategoryData
open CategoryTheory.TricategoryCells CategoryTheory.TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryCells.{x, w, v, u} B]
variable {a b c d : B} (g : b ⟶ c) (h : c ⟶ d)

/-- The conjugate of `μ` spans the stated boundary. -/
noncomputable example :
    (whiskerLeft₂ g (lUnit₂Inv h) ≫ assoc₂Inv g (𝟙 c) h ≫ whiskerRight₂ (rUnit₂ g) h)
      ≅ 𝟙 (g ≫ h) :=
  unitorConjIso g h


end CategoryTheory.Tricategory.Adjunction.ConjugateTests
