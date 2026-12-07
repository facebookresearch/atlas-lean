/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence

/-!
# Actual composition and products of pseudofunctor quasi-inverses

The prescribed inverse pseudofunctors remain the actual composite
or product of the original inverses. Their unit and counit
equivalences are constructed from the two original equivalences,
with their whole pseudofunctor composition equalities retained.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.QuasiInverse

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

variable {F : A ⥤ᵖ B} {G : B ⥤ᵖ C} (QF : F.QuasiInverse) (QG : G.QuasiInverse)

/-- The composite source round trip retains both original unit equivalences and the actual inverse composition. -/
def compUnit : Bicategory.Equivalence
    ((F.comp G).comp (QG.inverse.comp QF.inverse)) (Pseudofunctor.id A) :=
  (Bicategory.Equivalence.rebase
    ((Pseudofunctor.comp_assoc (F.comp G) QG.inverse QF.inverse).symm.trans
      (congrArg (fun K => K.comp QF.inverse) (Pseudofunctor.comp_assoc F G QG.inverse)))
    (congrArg (fun K => K.comp QF.inverse) (Pseudofunctor.comp_id' F)).symm
    (Pseudofunctor.equivPfWhiskerRight QF.inverse
      (Pseudofunctor.equivPfWhiskerLeft F QG.unitEquiv))).trans QF.unitEquiv

/-- The composite target round trip retains both original counit equivalences and the actual inverse composition. -/
def compCounit : Bicategory.Equivalence
    ((QG.inverse.comp QF.inverse).comp (F.comp G)) (Pseudofunctor.id C) :=
  (Bicategory.Equivalence.rebase
    ((Pseudofunctor.comp_assoc QG.inverse QF.inverse (F.comp G)).trans
      ((congrArg (Pseudofunctor.comp QG.inverse) (Pseudofunctor.comp_assoc QF.inverse F G).symm).trans
        (Pseudofunctor.comp_assoc QG.inverse (QF.inverse.comp F) G).symm))
    (congrArg (fun K => K.comp G) (Pseudofunctor.comp_id' QG.inverse)).symm
    (Pseudofunctor.equivPfWhiskerRight G
      (Pseudofunctor.equivPfWhiskerLeft QG.inverse QF.counitEquiv))).trans QG.counitEquiv

/-- The two prescribed actual inverses compose to a genuine quasi-inverse of the same composite pseudofunctor. -/
def comp : (F.comp G).QuasiInverse where
  inverse := QG.inverse.comp QF.inverse
  unitEquiv := compUnit QF QG
  counitEquiv := compCounit QF QG

/-- The complete composite inverse remains the actual composite of the two original inverses. -/
theorem comp_inverse : (comp QF QG).inverse = QG.inverse.comp QF.inverse := rfl

/-- The actual identity pseudofunctor has its exact identity quasi-inverse. -/
def id (A : Type uA) [Bicategory.{wA, vA} A] : (Pseudofunctor.id A).QuasiInverse where
  inverse := Pseudofunctor.id A
  unitEquiv := Bicategory.Equivalence.rebase (Pseudofunctor.id_comp' (Pseudofunctor.id A)) rfl
    (Bicategory.Equivalence.id (Pseudofunctor.id A))
  counitEquiv := Bicategory.Equivalence.rebase (Pseudofunctor.id_comp' (Pseudofunctor.id A)) rfl
    (Bicategory.Equivalence.id (Pseudofunctor.id A))

theorem prodMap_identity (A : Type uA) [Bicategory.{wA, vA} A]
    (C : Type uC) [Bicategory.{wC, vC} C] :
    Pseudofunctor.prodMap (Pseudofunctor.id A) (Pseudofunctor.id C) = Pseudofunctor.id (A × C) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl

variable {H : C ⥤ᵖ D} (QH : H.QuasiInverse)

/-- The actual product of two prescribed inverses is a genuine quasi-inverse of their whole product pseudofunctor. -/
def prodMap : (Pseudofunctor.prodMap F H).QuasiInverse where
  inverse := Pseudofunctor.prodMap QF.inverse QH.inverse
  unitEquiv := Bicategory.Equivalence.rebase
    (Pseudofunctor.prodMap_comp F QF.inverse H QH.inverse) (prodMap_identity A C).symm
    (Pseudofunctor.equivProdMap QF.unitEquiv QH.unitEquiv)
  counitEquiv := Bicategory.Equivalence.rebase
    (Pseudofunctor.prodMap_comp QF.inverse F QH.inverse H) (prodMap_identity B D).symm
    (Pseudofunctor.equivProdMap QF.counitEquiv QH.counitEquiv)

/-- The complete product inverse retains both same original inverse functors. -/
theorem prodMap_inverse : (prodMap QF QH).inverse = Pseudofunctor.prodMap QF.inverse QH.inverse := rfl

end CategoryTheory.Pseudofunctor.QuasiInverse
