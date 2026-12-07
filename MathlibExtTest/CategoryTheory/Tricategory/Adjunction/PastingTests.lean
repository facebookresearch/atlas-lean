/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Adjunction.Pasting

/-!
# Pasting adjunction tests

Representative pins for the neutral pasting adjunctions: the pentagon source
2-cell and one representative unit source 2-cell as left adjoints of the stated
composite right adjoints. The remaining unit pasting is proved in production
(`MathlibExt/CategoryTheory/Tricategory/Adjunction/Pasting.lean`) and counted
as an implicit test. No terminal-only tests.
-/

namespace CategoryTheory.Tricategory.Adjunction.PastingTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.TricategoryData
open CategoryTheory.TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]
variable {a b c d e : B}

/-- `pentSrc f g h i` is left adjoint to the composite of pseudo-inverses. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i ⊣
      (whiskerLeft₂ f (assoc₂Inv g h i) ≫ assoc₂Inv f (g ≫ h) i ≫
        whiskerRight₂ (assoc₂Inv f g h) i) :=
  pentSrcAdj f g h i

/-- `lUnitSrc f g` is left adjoint to `λ• ▷ₜ g`. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    lUnitSrc f g ⊣ whiskerRight₂ (lUnit₂Inv f) g :=
  lUnitSrcAdj f g

end CategoryTheory.Tricategory.Adjunction.PastingTests
