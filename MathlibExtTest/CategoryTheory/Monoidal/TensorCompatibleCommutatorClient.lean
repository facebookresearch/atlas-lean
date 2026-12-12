/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Monoidal.Functor.Commutator

/-!
# Ordinary clients of tensor compatibility and transported commutators

Each client restates one exported result at its full signature and closes it by
applying that result, so the premises and the orientation of the original tensor
equation are the ones being checked.

The hypothesis used throughout is the ordinary tensor equation of a natural
isomorphism between the given monoidal functors. It is not a braiding or a braid
law: the commutator isomorphism `κ` below is an arbitrary isomorphism
`X ⊗ Y ≅ Y ⊗ X`, no `BraidedCategory` instance is assumed anywhere, and no
hexagon, symmetry or unit equation is used or implied.
-/

noncomputable section

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory

universe uA vA uB vB uC vC uD vD

namespace MathlibExtTest.CategoryTheory.Monoidal.TensorCompatibleCommutator

variable {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {B : Type uB} [Category.{vB} B] [MonoidalCategory B]
  {C : Type uC} [Category.{vC} C] [MonoidalCategory C]

/-- The defining tensor equation, in the original left-to-right orientation:
the lax structure map of the source functor followed by the component at the
tensor equals the tensored components followed by the structure map of the
target functor. -/
example {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (i : F ≅ G)
    (hi : NatIso.IsTensorCompatible i) (X Y : A) :
    Functor.LaxMonoidal.μ F X Y ≫ (i.app (X ⊗ Y)).hom =
      (tensorIso (i.app X) (i.app Y)).hom ≫ Functor.LaxMonoidal.μ G X Y :=
  hi X Y

/-- Inversion keeps tensor compatibility. -/
example {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (i : F ≅ G)
    (hi : NatIso.IsTensorCompatible i) :
    NatIso.IsTensorCompatible i.symm :=
  NatIso.IsTensorCompatible.symm i hi

/-- Composition keeps tensor compatibility, in the original argument order. -/
example {F G H : A ⥤ B} [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (i : F ≅ G) (j : G ≅ H)
    (hi : NatIso.IsTensorCompatible i) (hj : NatIso.IsTensorCompatible j) :
    NatIso.IsTensorCompatible (i ≪≫ j) :=
  NatIso.IsTensorCompatible.trans i j hi hj

/-- Right whiskering by a monoidal functor keeps tensor compatibility. -/
example {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (i : F ≅ G)
    (hi : NatIso.IsTensorCompatible i) (J : B ⥤ C) [J.Monoidal] :
    NatIso.IsTensorCompatible (Functor.isoWhiskerRight i J) :=
  NatIso.IsTensorCompatible.whiskerRight i hi J

/-- Left whiskering by a monoidal functor keeps tensor compatibility. -/
example {F G : B ⥤ C} [F.Monoidal] [G.Monoidal] (L : A ⥤ B) [L.Monoidal]
    (i : F ≅ G) (hi : NatIso.IsTensorCompatible i) :
    NatIso.IsTensorCompatible (Functor.isoWhiskerLeft L i) :=
  NatIso.IsTensorCompatible.whiskerLeft L i hi

/-- The associator of three monoidal functors is tensor compatible. -/
example (F : A ⥤ B) [F.Monoidal] (G : B ⥤ C) [G.Monoidal]
    {D : Type uD} [Category.{vD} D] [MonoidalCategory D] (H : C ⥤ D) [H.Monoidal] :
    NatIso.IsTensorCompatible (Functor.associator F G H) :=
  NatIso.IsTensorCompatible.associator F G H

/-- The transported commutator has the mapped endpoints, for an arbitrary
isomorphism `κ : X ⊗ Y ≅ Y ⊗ X` and with no braiding assumed. -/
example (H : A ⥤ B) [H.Monoidal] (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    H.obj X ⊗ H.obj Y ≅ H.obj Y ⊗ H.obj X :=
  Functor.Monoidal.commutatorIso H X Y κ

/-- The transport is the original three-stage word: the structure map, the
mapped isomorphism, then the inverse structure map at the swapped pair. -/
example (H : A ⥤ B) [H.Monoidal] (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    Functor.Monoidal.commutatorIso H X Y κ =
      Functor.Monoidal.μIso H X Y ≪≫ H.mapIso κ ≪≫
        (Functor.Monoidal.μIso H Y X).symm :=
  rfl

/-- A tensor-compatible natural isomorphism intertwines the two transported
commutators, in the original orientation: the source commutator followed by the
swapped tensored components equals the tensored components followed by the
target commutator. -/
example {H K : A ⥤ B} [H.Monoidal] [K.Monoidal] (m : H ≅ K)
    (hTensor : NatIso.IsTensorCompatible m) (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    Functor.Monoidal.commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X) =
      tensorIso (m.app X) (m.app Y) ≪≫ Functor.Monoidal.commutatorIso K X Y κ :=
  Functor.Monoidal.commutatorIso_naturality m hTensor X Y κ

/-- The same intertwining at the level of the forward components. -/
example {H K : A ⥤ B} [H.Monoidal] [K.Monoidal] (m : H ≅ K)
    (hTensor : NatIso.IsTensorCompatible m) (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    (Functor.Monoidal.commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X)).hom =
      (tensorIso (m.app X) (m.app Y) ≪≫
        Functor.Monoidal.commutatorIso K X Y κ).hom :=
  congrArg Iso.hom (Functor.Monoidal.commutatorIso_naturality m hTensor X Y κ)

/-- The same intertwining at the level of the inverse components. -/
example {H K : A ⥤ B} [H.Monoidal] [K.Monoidal] (m : H ≅ K)
    (hTensor : NatIso.IsTensorCompatible m) (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    (Functor.Monoidal.commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X)).inv =
      (tensorIso (m.app X) (m.app Y) ≪≫
        Functor.Monoidal.commutatorIso K X Y κ).inv :=
  congrArg Iso.inv (Functor.Monoidal.commutatorIso_naturality m hTensor X Y κ)

/-- The inverse of a tensor-compatible isomorphism also intertwines the
transported commutators, which uses only the inversion lemma above. -/
example {H K : A ⥤ B} [H.Monoidal] [K.Monoidal] (m : H ≅ K)
    (hTensor : NatIso.IsTensorCompatible m) (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    Functor.Monoidal.commutatorIso K X Y κ ≪≫
        tensorIso (m.symm.app Y) (m.symm.app X) =
      tensorIso (m.symm.app X) (m.symm.app Y) ≪≫
        Functor.Monoidal.commutatorIso H X Y κ :=
  Functor.Monoidal.commutatorIso_naturality m.symm
    (NatIso.IsTensorCompatible.symm m hTensor) X Y κ

end MathlibExtTest.CategoryTheory.Monoidal.TensorCompatibleCommutator

#print axioms CategoryTheory.NatIso.IsTensorCompatible.symm
#print axioms CategoryTheory.NatIso.IsTensorCompatible.trans
#print axioms CategoryTheory.NatIso.IsTensorCompatible.whiskerRight
#print axioms CategoryTheory.NatIso.IsTensorCompatible.whiskerLeft
#print axioms CategoryTheory.NatIso.IsTensorCompatible.associator
#print axioms CategoryTheory.Functor.Monoidal.commutatorIso
#print axioms CategoryTheory.Functor.Monoidal.commutatorIso_naturality
