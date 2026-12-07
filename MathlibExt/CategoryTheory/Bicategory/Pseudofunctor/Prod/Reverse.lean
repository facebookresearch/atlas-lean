/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseRoundtrip
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Identity
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Swap

/-! Generic product-reversal APIs relocated from the existing source-orientation packet. -/

@[expose] public section

namespace CategoryTheory.Bicategory.Prod

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u wD vD uD


variable (A B C : Type v) [Bicategory.{x, w} A]
  [Bicategory.{x, w} B] [Bicategory.{x, w} C]

/-- The complete strict triple reversal used by the existing Op associator. -/
def reverseTriple : (A × B × C) ⥤ᵖ (C × B × A) :=
  (Bicategory.Prod.rev₃ A B C).toStrictlyUnitaryPseudofunctor.toPseudofunctor

/-- Both triple reversals retain all identity and composition constraint data. -/
theorem reverseTriple_involution :
    (reverseTriple A B C).comp (reverseTriple C B A) =
      Pseudofunctor.id (A × B × C) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

variable {D : Type uD} [Bicategory.{wD, vD} D]

/-- Reverse an actual tensor by the whole existing swap pseudofunctor. -/
def reverseTensor (K : (A × B) ⥤ᵖ D) : (B × A) ⥤ᵖ D :=
  (Bicategory.Prod.swap B A).toStrictlyUnitaryPseudofunctor.toPseudofunctor.comp K

/-- This is equality of full pseudofunctors, including mapId and mapComp. -/
theorem reverseTensor_involution (K : (A × B) ⥤ᵖ D) :
    reverseTensor B A (reverseTensor A B K) = K := by
  change (Bicategory.Prod.swap A B).toPseudofunctor.comp
      ((Bicategory.Prod.swap B A).toPseudofunctor.comp K) = K
  rw [← Pseudofunctor.comp_assoc, Gurski.AlgebraicTrihomFrames.swap_comp_swap_full,
    Pseudofunctor.id_comp']

/-- Whole triple-precomposition endpoints return after both actual reversals. -/
theorem reverseTriple_functor_involution (K : (A × B × C) ⥤ᵖ D) :
    (reverseTriple A B C).comp ((reverseTriple C B A).comp K) = K := by
  rw [← Pseudofunctor.comp_assoc, reverseTriple_involution, Pseudofunctor.id_comp']

/-- Reversing a precomposed adjoint record twice retains all of its actual caps. -/
theorem precomposeSymmTwice {X : Type u} [Bicategory.{x, w} X]
    (F : X ⥤ᵖ (A × B × C)) {P Q : (A × B × C) ⥤ᵖ D}
    (E : Bicategory.Equivalence P Q) :
    (Pseudofunctor.equivPfWhiskerLeft F E.symm').symm' =
      Pseudofunctor.equivPfWhiskerLeft F E := by
  cases E
  rfl

/-- Both full precompositions retain the entire original adjoint equivalence.
The whole hom and the complete point adjunctions are compared before extensionality. -/
theorem reverseTriple_equivalence_involution {P Q : (A × B × C) ⥤ᵖ D}
    (E : Bicategory.Equivalence P Q) :
    HEq (Pseudofunctor.equivPfWhiskerLeft (reverseTriple A B C)
      (Pseudofunctor.equivPfWhiskerLeft (reverseTriple C B A) E)) E := by
  let R := reverseTriple A B C
  let S := reverseTriple C B A
  have hRS : R.comp S = Pseudofunctor.id (A × B × C) :=
    reverseTriple_involution A B C
  have hHom : HEq (Pseudofunctor.pfWhiskerLeft R
      (Pseudofunctor.pfWhiskerLeft S E.hom)) E.hom :=
    (Pseudofunctor.pfWhiskerLeft_comp_pf (F := R) (G := S) E.hom).symm.trans
      ((Pseudofunctor.pfWhiskerLeft_functor_eq_heq hRS E.hom).trans
        (Pseudofunctor.pfWhiskerLeft_id_heq E.hom))
  exact Bicategory.Equivalence.heq_of_hom_appEquiv
    (reverseTriple_functor_involution A B C P)
    (reverseTriple_functor_involution A B C Q) _ E hHom (fun _ => HEq.rfl)


end CategoryTheory.Bicategory.Prod

namespace CategoryTheory.Gurski.AlgebraicTrihomFrames

universe w v u

variable {A : Type u} [Bicategory.{w, v} A]
  {B : Type u} [Bicategory.{w, v} B]
  {C : Type u} [Bicategory.{w, v} C]

/-- Compatibility name for the existing full product-reversal involution. -/
theorem rev₃_comp_rev₃_full :
    (Bicategory.Prod.rev₃ A B C).toPseudofunctor.comp
      (Bicategory.Prod.rev₃ C B A).toPseudofunctor = Pseudofunctor.id (A × B × C) :=
  Bicategory.Prod.reverseTriple_involution A B C

end CategoryTheory.Gurski.AlgebraicTrihomFrames
