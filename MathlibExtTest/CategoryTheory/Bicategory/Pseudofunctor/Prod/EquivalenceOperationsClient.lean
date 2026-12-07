/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairEquivalence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.QuasiInverseOperations

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.ProductOperations

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Pair

variable {F F' : A ⥤ᵖ B} {G G' : A ⥤ᵖ C}

example : pairDiagonal A = pair (Pseudofunctor.id A) (Pseudofunctor.id A) := rfl

example : (pairDiagonal A).comp (prodMap F G) = pair F G := pairDiagonal_prodMap F G

example (e : Bicategory.Equivalence F F') (k : Bicategory.Equivalence G G') :
    Bicategory.Equivalence (pair F G) (pair F' G') := pairEquivalence e k

end Pair

section QuasiInverse

variable {F : A ⥤ᵖ B} {G : B ⥤ᵖ C} {H : C ⥤ᵖ D}
  (QF : F.QuasiInverse) (QG : G.QuasiInverse) (QH : H.QuasiInverse)

example : Bicategory.Equivalence
    ((F.comp G).comp (QG.inverse.comp QF.inverse)) (Pseudofunctor.id A) :=
  QuasiInverse.compUnit QF QG

example : Bicategory.Equivalence
    ((QG.inverse.comp QF.inverse).comp (F.comp G)) (Pseudofunctor.id C) :=
  QuasiInverse.compCounit QF QG

example : (QuasiInverse.comp QF QG).inverse = QG.inverse.comp QF.inverse :=
  QuasiInverse.comp_inverse QF QG

example : (QuasiInverse.id A).inverse = Pseudofunctor.id A := rfl

example : prodMap (Pseudofunctor.id A) (Pseudofunctor.id C) = Pseudofunctor.id (A × C) :=
  QuasiInverse.prodMap_identity A C

example : (QuasiInverse.prodMap QF QH).inverse = prodMap QF.inverse QH.inverse :=
  QuasiInverse.prodMap_inverse QF QH

example : Bicategory.Equivalence
    ((prodMap F H).comp (prodMap QF.inverse QH.inverse)) (Pseudofunctor.id (A × C)) :=
  (QuasiInverse.prodMap QF QH).unitEquiv

example : Bicategory.Equivalence
    ((prodMap QF.inverse QH.inverse).comp (prodMap F H)) (Pseudofunctor.id (B × D)) :=
  (QuasiInverse.prodMap QF QH).counitEquiv

end QuasiInverse

#print axioms CategoryTheory.Pseudofunctor.pairEquivalence
#print axioms CategoryTheory.Pseudofunctor.QuasiInverse.comp
#print axioms CategoryTheory.Pseudofunctor.QuasiInverse.prodMap

end MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.ProductOperations
