/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.EssentialImage

/-!
# Essential surjectivity of a composite

Generic helper: if `F ⋙ G` is essentially surjective then `G` is.
Lives under `CategoryTheory.Functor` as it is category-generic.

## Main results

* `Functor.essSurj_of_comp` — second factor of ess-surj composite is ess-surj.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Second factor of an essentially surjective composite is essentially surjective. -/
theorem essSurj_of_comp (F : C ⥤ D) (G : D ⥤ E) [(F ⋙ G).EssSurj] : G.EssSurj where
  mem_essImage Y := ⟨F.obj ((F ⋙ G).objPreimage Y), ⟨(F ⋙ G).objObjPreimageIso Y⟩⟩

end Functor

end CategoryTheory
