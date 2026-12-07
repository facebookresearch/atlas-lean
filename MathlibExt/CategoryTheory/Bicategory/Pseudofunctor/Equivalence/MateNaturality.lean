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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.UnitSquare

/-!
# Naturality conjugated through all four chosen adjoint legs

The pointwise component mate and the argument mate identify the conjugate of
an equivalence's naturality with the original inverse transformation's
naturality. The four adjunctions are precisely the supplied component
adjunctions and the two pseudofunctor images of the supplied argument
adjunction, including their original units and counits.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {P Q : A ⥤ᵖ B}

/-- Naturality at a left adjoint conjugates to inverse-transformation naturality
at its actual right adjoint, with all four original chosen cap records. -/
theorem conjugate_hom_naturality (E : Bicategory.Equivalence P Q)
    {a b : A} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    conjugateEquiv
        ((appEquiv E a).toAdjunction.comp (Q.mapAdjunction adj))
        ((P.mapAdjunction adj).comp (appEquiv E b).toAdjunction)
        (E.hom.naturality f).hom = (E.inv.naturality g).hom := by
  exact (iterated_mateEquiv_conjugateEquiv
      (appEquiv E a).toAdjunction (appEquiv E b).toAdjunction
      (P.mapAdjunction adj) (Q.mapAdjunction adj) (E.hom.naturality f).hom).symm.trans
    ((congrArg (mateEquiv (Q.mapAdjunction adj) (P.mapAdjunction adj))
      (appEquiv_mateEquiv E f)).trans
      (StrongTrans.mapAdjunction_naturality E.inv adj))

/-- The inverse naturality Iso uses the same four actual chosen adjunctions. -/
theorem conjugate_inv_naturality (E : Bicategory.Equivalence P Q)
    {a b : A} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    conjugateEquiv
        ((P.mapAdjunction adj).comp (appEquiv E b).toAdjunction)
        ((appEquiv E a).toAdjunction.comp (Q.mapAdjunction adj))
        (E.hom.naturality f).inv = (E.inv.naturality g).inv := by
  exact congrArg Iso.inv
    (Iso.ext (conjugate_hom_naturality E adj) :
      conjugateIsoEquiv
          ((appEquiv E a).toAdjunction.comp (Q.mapAdjunction adj))
          ((P.mapAdjunction adj).comp (appEquiv E b).toAdjunction)
          (E.hom.naturality f) = E.inv.naturality g)

end CategoryTheory.Bicategory.Equivalence
