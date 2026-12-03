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

A square whose four sides have adjoints can be mated in either direction.  This file identifies
the result of first taking the vertical mate and then the horizontal mate with the canonical
uniqueness isomorphism between the two composite right adjoints.  It is a reusable form of
doctrinal adjunction: no concrete construction of either right adjoint enters the statement.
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

/-- A square presented simultaneously on the left- and right-adjoint sides, with a proof that the
right square is the mate of the left square.  Requiring both cells to be isomorphisms records an
exact (Beck--Chevalley) square rather than merely a lax or oplax square. -/
structure ExactMateSquare (adjG : K ⊣ G) (adjH : M ⊣ H)
    (L₁ : Functor A B) (L₂ : Functor C D) where
  /-- The square between the left adjoints. -/
  left : L₂ ⋙ M ≅ K ⋙ L₁
  /-- The square between the right adjoints. -/
  right : G ⋙ L₂ ≅ L₁ ⋙ H
  /-- The right square is the mate of the left square. -/
  right_hom : right.hom = mateEquiv adjG adjH left.hom

/-- Conjugating an invertible comparison of left adjoints agrees with uniqueness of right
adjoints after transporting the second adjunction to the same left adjoint. -/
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

/-- Taking the vertical and horizontal mates gives the uniqueness comparison of the composite
right adjoints. Mathlib's iterated-mate theorem provides the conjugation step. -/
theorem mateEquiv_mateEquiv_eq_rightAdjointUniq_hom
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (theta : L₂ ⋙ M ≅ K ⋙ L₁) :
    mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom) =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft theta)).hom := by
  rw [iterated_mateEquiv_conjugateEquiv adjG adjH adj₂ adj₁]
  exact conjugateEquiv_eq_rightAdjointUniq_ofNatIsoLeft_hom _ _ theta

/-- The iterated mate of an invertible square is invertible.  Notice that a single mate need not
preserve invertibility; the second mate is what turns the comparison into conjugacy between the
two composite adjunctions. -/
theorem isIso_mateEquiv_mateEquiv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (theta : L₂ ⋙ M ≅ K ⋙ L₁) :
    IsIso (mateEquiv adj₁ adj₂ (mateEquiv adjG adjH theta.hom)) := by
  rw [mateEquiv_mateEquiv_eq_rightAdjointUniq_hom]
  infer_instance

/-- In an exact mate square, the horizontal mate of the right square is the canonical uniqueness
comparison between composite right adjoints. -/
theorem ExactMateSquare.horizontalMate_eq_rightAdjointUniq_hom
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    mateEquiv adj₁ adj₂ S.right.hom =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left)).hom := by
  rw [S.right_hom]
  exact mateEquiv_mateEquiv_eq_rightAdjointUniq_hom adj₁ adj₂ adjG adjH S.left

/-- The horizontal mate in an exact mate square is invertible. -/
theorem ExactMateSquare.isIso_horizontalMate
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    IsIso (mateEquiv adj₁ adj₂ S.right.hom) := by
  rw [S.horizontalMate_eq_rightAdjointUniq_hom adj₁ adj₂]
  infer_instance

/-- The invertible horizontal mate carried by an exact square. -/
noncomputable def ExactMateSquare.horizontalMateIso
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    R₁ ⋙ G ≅ H ⋙ R₂ := by
  letI : IsIso (mateEquiv adj₁ adj₂ S.right.hom) :=
    S.isIso_horizontalMate adj₁ adj₂
  exact asIso (mateEquiv adj₁ adj₂ S.right.hom)

/-- As an isomorphism, the horizontal mate is exactly the canonical uniqueness isomorphism
between the two composite right adjoints. -/
theorem ExactMateSquare.horizontalMateIso_eq_rightAdjointUniq
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    S.horizontalMateIso adj₁ adj₂ =
      (adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left) := by
  apply Iso.ext
  exact S.horizontalMate_eq_rightAdjointUniq_hom adj₁ adj₂

/-- The inverse horizontal mate is the inverse of the canonical right-adjoint uniqueness
isomorphism. -/
theorem ExactMateSquare.horizontalMateIso_inv_eq_rightAdjointUniq_inv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    (S.horizontalMateIso adj₁ adj₂).inv =
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left)).inv :=
  congrArg Iso.inv (S.horizontalMateIso_eq_rightAdjointUniq adj₁ adj₂)

end CategoryTheory.Adjunction
