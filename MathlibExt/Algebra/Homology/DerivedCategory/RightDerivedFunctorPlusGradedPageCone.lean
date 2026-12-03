/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusGradedPageMap

/-!
# The actual graded abutment as a limit of right-derived pages

The graded abutment of a bounded-below right-derived truncation sequence is a
limiting cone on the actual incoming-zero page tower. Its cone legs are the
inverse graded comparison followed by the original tower projections. The
limiting property is transported through the comparison constructed from the
actual cohomological lower bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Functor

open Limits Opposite

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The cone with the actual associated graded as point and the actual
graded-to-page maps as projections. -/
def rightDerivedFunctorPlusGradedPageCone
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    Cone (F.rightDerivedFunctorPlusPageTower K p q) where
  pt := F.rightDerivedFunctorPlusGraded K (p + q) p
  π :=
    { app := fun k => F.rightDerivedFunctorPlusGradedToPage K b p q k.unop
      naturality := by
        intro i j f
        letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
        change (𝟙 _) ≫
            ((F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).inv ≫
              limit.π (F.rightDerivedFunctorPlusPageTower K p q) j) =
          ((F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).inv ≫
            limit.π (F.rightDerivedFunctorPlusPageTower K p q) i) ≫
              (F.rightDerivedFunctorPlusPageTower K p q).map f
        rw [Category.id_comp, Category.assoc, limit.w] }

/-- Each cone leg is the original graded-to-page map. -/
@[simp]
theorem rightDerivedFunctorPlusGradedPageCone_π
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) (k : ℕ) :
    (F.rightDerivedFunctorPlusGradedPageCone K b p q).π.app (op k) =
      F.rightDerivedFunctorPlusGradedToPage K b p q k := rfl

/-- The actual lower bound makes the cone on the actual graded abutment
limiting, through the earned infinity-to-graded comparison. -/
def rightDerivedFunctorPlusGradedPageConeIsLimit
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    IsLimit (F.rightDerivedFunctorPlusGradedPageCone K b p q) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  let e := F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q
  let eC : limit.cone (F.rightDerivedFunctorPlusPageTower K p q) ≅
      F.rightDerivedFunctorPlusGradedPageCone K b p q :=
    Cone.ext e (fun k => by
      change limit.π (F.rightDerivedFunctorPlusPageTower K p q) k =
        e.hom ≫ (e.inv ≫ limit.π (F.rightDerivedFunctorPlusPageTower K p q) k)
      rw [Iso.hom_inv_id_assoc])
  exact (limit.isLimit (F.rightDerivedFunctorPlusPageTower K p q)).ofIsoLimit eC

end CategoryTheory.Functor
