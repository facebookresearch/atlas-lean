/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Adjunction/MateUniqueness.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Iterated mates and uniqueness of composite right adjoints

Given four adjunctions and an invertible starting comparison
`theta : L₂ ⋙ M ≅ K ⋙ L₁`, taking its vertical and horizontal mates gives the canonical
uniqueness isomorphism `R₁ ⋙ G ≅ H ⋙ R₂` between the two composite right adjoints. The second
composite adjunction is transported along `theta` to the same left adjoint as the first.
The invertibility of the starting comparison is required; four adjunctions alone do not make
the double mate of an arbitrary natural transformation invertible.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open CategoryTheory

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : Functor A B} {R₁ : Functor B A}
variable {L₂ : Functor C D} {R₂ : Functor D C}
variable {K : Functor C A} {G : Functor A C}
variable {M : Functor D B} {H : Functor B D}

/-- An invertible comparison `left : L₂ ⋙ M ≅ K ⋙ L₁` and its invertible mate
`right : G ⋙ L₂ ≅ L₁ ⋙ H`, satisfying
`right.hom = mateEquiv adjG adjH left.hom`. This records an exact Beck--Chevalley square for
the two supplied adjunctions `K ⊣ G` and `M ⊣ H`. -/
structure ExactMateSquare (adjG : K ⊣ G) (adjH : M ⊣ H)
    (L₁ : Functor A B) (L₂ : Functor C D) where
  /-- The invertible comparison `L₂ ⋙ M ≅ K ⋙ L₁`. -/
  left : L₂ ⋙ M ≅ K ⋙ L₁
  /-- The invertible comparison `G ⋙ L₂ ≅ L₁ ⋙ H`. -/
  right : G ⋙ L₂ ≅ L₁ ⋙ H
  /-- The equality `right.hom = mateEquiv adjG adjH left.hom`. -/
  right_hom : right.hom = mateEquiv adjG adjH left.hom

/-- Conjugating an invertible comparison of left adjoints agrees with uniqueness of right
adjoints: for `theta : F' ≅ F`,
`conjugateEquiv adj adj' theta.hom = (adj.rightAdjointUniq (adj'.ofNatIsoLeft theta)).hom`.
Both sides are natural transformations `U ⟶ U'` for the two supplied adjunctions. -/
theorem conjugateEquiv_eq_rightAdjointUniq_ofNatIsoLeft_hom
    {F F' : A ⥤ B} {U U' : B ⥤ A}
    (adj : F ⊣ U) (adj' : F' ⊣ U') (theta : F' ≅ F) :
    conjugateEquiv adj adj' theta.hom =
      (adj.rightAdjointUniq (adj'.ofNatIsoLeft theta)).hom := by
  ext X
  apply ((adj'.ofNatIsoLeft theta).homEquiv (U.obj X) X).symm.injective
  rw [homEquiv_symm_rightAdjointUniq_hom_app, homEquiv_ofNatIsoLeft_symm_apply,
    homEquiv_counit]
  rw [conjugateEquiv_counit]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- For an invertible `theta : L₂ ⋙ M ≅ K ⋙ L₁`, the two iterated mates satisfy
`mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom) =
((adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft theta)).hom`.
This is an equality of natural transformations `R₁ ⋙ G ⟶ H ⋙ R₂`. -/
theorem mateEquiv_mateEquiv_eq_rightAdjointUniq_hom
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (theta : L₂ ⋙ M ≅ K ⋙ L₁) :
    mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom) =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft theta)).hom := by
  rw [iterated_mateEquiv_conjugateEquiv adjG adjH adj₂ adj₁]
  exact conjugateEquiv_eq_rightAdjointUniq_ofNatIsoLeft_hom _ _ theta

/-- The double mate `mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom) :
R₁ ⋙ G ⟶ H ⋙ R₂` is invertible when `theta : L₂ ⋙ M ≅ K ⋙ L₁` is invertible and all four
displayed adjunctions are supplied. A single mate need not preserve invertibility. -/
theorem isIso_mateEquiv_mateEquiv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (theta : L₂ ⋙ M ≅ K ⋙ L₁) :
    IsIso (mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom)) := by
  rw [mateEquiv_mateEquiv_eq_rightAdjointUniq_hom]
  infer_instance

/-- In an exact mate square `S`,
`mateEquiv adj₁ adj₂ S.right.hom =
((adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft S.left)).hom`.
Both sides map `R₁ ⋙ G` to `H ⋙ R₂` for the four supplied adjunctions. -/
theorem ExactMateSquare.horizontalMate_eq_rightAdjointUniq_hom
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    mateEquiv adj₁ adj₂ S.right.hom =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left)).hom := by
  rw [S.right_hom]
  exact mateEquiv_mateEquiv_eq_rightAdjointUniq_hom adj₁ adj₂ adjG adjH S.left

/-- The horizontal mate `mateEquiv adj₁ adj₂ S.right.hom : R₁ ⋙ G ⟶ H ⋙ R₂` is invertible
for an exact mate square `S` and the two supplied horizontal adjunctions. -/
theorem ExactMateSquare.isIso_horizontalMate
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    IsIso (mateEquiv adj₁ adj₂ S.right.hom) := by
  rw [S.horizontalMate_eq_rightAdjointUniq_hom adj₁ adj₂]
  infer_instance

/-- The natural isomorphism `R₁ ⋙ G ≅ H ⋙ R₂` whose forward map is
`mateEquiv adj₁ adj₂ S.right.hom`, for an exact mate square and the supplied adjunctions. -/
noncomputable def ExactMateSquare.horizontalMateIso
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    R₁ ⋙ G ≅ H ⋙ R₂ := by
  letI : IsIso (mateEquiv adj₁ adj₂ S.right.hom) :=
    S.isIso_horizontalMate adj₁ adj₂
  exact asIso (mateEquiv adj₁ adj₂ S.right.hom)

/-- The isomorphisms from `R₁ ⋙ G` to `H ⋙ R₂` satisfy
`S.horizontalMateIso adj₁ adj₂ =
(adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft S.left)`.
The right-hand adjunction is transported along the actual invertible cell `S.left`. -/
theorem ExactMateSquare.horizontalMateIso_eq_rightAdjointUniq
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    S.horizontalMateIso adj₁ adj₂ =
      (adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left) := by
  apply Iso.ext
  exact S.horizontalMate_eq_rightAdjointUniq_hom adj₁ adj₂

/-- The inverse natural transformations `H ⋙ R₂ ⟶ R₁ ⋙ G` satisfy
`(S.horizontalMateIso adj₁ adj₂).inv =
((adjG.comp adj₁).rightAdjointUniq ((adj₂.comp adjH).ofNatIsoLeft S.left)).inv`. -/
theorem ExactMateSquare.horizontalMateIso_inv_eq_rightAdjointUniq_inv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    (S.horizontalMateIso adj₁ adj₂).inv =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left)).inv :=
  congrArg Iso.inv (S.horizontalMateIso_eq_rightAdjointUniq adj₁ adj₂)

end CategoryTheory.Adjunction
