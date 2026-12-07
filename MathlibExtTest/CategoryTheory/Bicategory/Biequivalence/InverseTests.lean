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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit

/-!
# Public chosen-inverse API regression clients

These clients retain six independent universe levels, arbitrary original
two-cells, whole hom functors, selected comparison images and complete
naturality/unit equations. They do not identify a chosen representative
with the original object or assume a packaged inverse pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

namespace ChosenInverseTests

theorem object_representative (hF : F.IsBiequivalence) (c : C) :
    (inversePrelax hF).obj c = objPreimage hF c :=
  inversePrelax_obj hF c

theorem whole_hom_functor (hF : F.IsBiequivalence) (c d : C) :
    (inversePrelax hF).mapFunctor c d = inverseHomFunctor hF c d :=
  inversePrelax_mapFunctor hF c d

/-- The chosen heterogeneous hom transport uses the generic specified-
equivalence theorem while retaining all six B/C universe parameters. -/
theorem hom_transport_equivalence_client
    (hF : F.IsBiequivalence) (c d : C) :
    (homTransport hF c d).IsEquivalence :=
  homTransport_isEquivalence hF c d

theorem one_cell_action (hF : F.IsBiequivalence) {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map f =
      (localMapEquivalence hF c d).inverse.obj ((homTransport hF c d).obj f) :=
  inversePrelax_map hF f

theorem arbitrary_two_cell_action (hF : F.IsBiequivalence)
    {c d : C} {f g : c ⟶ d} (η : f ⟶ g) :
    (inversePrelax hF).map₂ η =
      (localMapEquivalence hF c d).inverse.map ((homTransport hF c d).map η) :=
  rfl

theorem actual_comparison_square (hF : F.IsBiequivalence)
    {c d : C} {f g : c ⟶ d} (η : f ⟶ g) :
    F.map₂ ((inversePrelax hF).map₂ η) ≫ (inversePrelaxMapIso hF g).hom =
      (inversePrelaxMapIso hF f).hom ≫ (homTransport hF c d).map η :=
  inversePrelaxMapIso_naturality hF η

theorem identity_hom_image (hF : F.IsBiequivalence) (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).hom =
      (inversePrelaxMapIdImageIso hF c).hom :=
  inversePrelaxMapIdIso_hom_map hF c

theorem identity_inv_image (hF : F.IsBiequivalence) (c : C) :
    (localMap hF c c).map (inversePrelaxMapIdIso hF c).inv =
      (inversePrelaxMapIdImageIso hF c).inv :=
  inversePrelaxMapIdIso_inv_map hF c

theorem compositor_hom_image (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (localMap hF a c).map (inversePrelaxMapCompIso hF f g).hom =
      (inversePrelaxMapCompImageIso hF f g).hom :=
  inversePrelaxMapCompIso_hom_map hF f g

theorem compositor_inv_image (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (localMap hF a c).map (inversePrelaxMapCompIso hF f g).inv =
      (inversePrelaxMapCompImageIso hF f g).inv :=
  inversePrelaxMapCompIso_inv_map hF f g

theorem left_naturality (hF : F.IsBiequivalence)
    {a b c : C} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (inversePrelax hF).map₂ (η ▷ g) ≫
        (inversePrelaxMapCompIso hF f' g).hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePrelax hF).map₂ η ▷ (inversePrelax hF).map g :=
  inversePrelaxMapCompIso_naturality_left hF η g

theorem right_naturality (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (inversePrelax hF).map₂ (f ◁ η) ≫
        (inversePrelaxMapCompIso hF f g').hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePrelax hF).map f ◁ (inversePrelax hF).map₂ η :=
  inversePrelaxMapCompIso_naturality_right hF f η

theorem left_unitor (hF : F.IsBiequivalence) {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map₂ (λ_ f).hom =
      (inversePrelaxMapCompIso hF (𝟙 c) f).hom ≫
        (inversePrelaxMapIdIso hF c).hom ▷ (inversePrelax hF).map f ≫
        (λ_ ((inversePrelax hF).map f)).hom :=
  inversePrelaxMapIdIso_leftUnitor hF f

theorem right_unitor (hF : F.IsBiequivalence) {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map₂ (ρ_ f).hom =
      (inversePrelaxMapCompIso hF f (𝟙 d)).hom ≫
        (inversePrelax hF).map f ◁ (inversePrelaxMapIdIso hF d).hom ≫
        (ρ_ ((inversePrelax hF).map f)).hom :=
  inversePrelaxMapIdIso_rightUnitor hF f

theorem transport_associator (hF : F.IsBiequivalence)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (homTransport hF a d).map (α_ f g h).hom ≫
        (homTransportMapCompIso hF f (g ≫ h)).hom ≫
        (homTransport hF a b).obj f ◁ (homTransportMapCompIso hF g h).hom =
      (homTransportMapCompIso hF (f ≫ g) h).hom ≫
        (homTransportMapCompIso hF f g).hom ▷ (homTransport hF c d).obj h ≫
        (α_ ((homTransport hF a b).obj f)
          ((homTransport hF b c).obj g) ((homTransport hF c d).obj h)).hom :=
  homTransportMapCompIso_associator hF f g h

end ChosenInverseTests

end CategoryTheory.Pseudofunctor.IsBiequivalence

#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.objectPreimageData
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.objPreimage
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.objObjPreimageEquivalence
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_obj
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_hom
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_inv
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_hom
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_inv
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_isEquivalence
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.localMap
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.localMap_isEquivalence
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.localMapEquivalence
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inverseHomFunctor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_obj
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_mapFunctor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIso_naturality
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.localMapFullyFaithful
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdImageIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdImageIso_hom
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_hom_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_inv_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompImageIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompImageIso_hom
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_hom_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_inv_map
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_naturality_left
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_naturality_right
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_leftUnitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_rightUnitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_associator
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_naturality_left
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_naturality_right
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_leftUnitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_rightUnitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.object_representative
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.whole_hom_functor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.one_cell_action
#print axioms
  CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.arbitrary_two_cell_action
#print axioms
  CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.actual_comparison_square
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.identity_hom_image
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.identity_inv_image
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.compositor_hom_image
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.compositor_inv_image
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.left_naturality
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.right_naturality
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.left_unitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.right_unitor
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.transport_associator

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.objectPreimageData,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.objPreimage,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.objObjPreimageEquivalence,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_obj,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_hom,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_inv,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_hom,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_inv,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransport_isEquivalence,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.localMap,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.localMap_isEquivalence,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.localMapEquivalence,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inverseHomFunctor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_obj,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_mapFunctor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelax_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIso_naturality,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.localMapFullyFaithful,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdImageIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdImageIso_hom,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_hom_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_inv_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompImageIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompImageIso_hom,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_hom_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_inv_map,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_naturality_left,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_naturality_right,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_leftUnitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapIdIso_rightUnitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.homTransportMapCompIso_associator,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_naturality_left,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapCompIso_naturality_right,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_leftUnitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.inversePrelaxMapIdIso_rightUnitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.object_representative,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.whole_hom_functor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.one_cell_action,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.arbitrary_two_cell_action,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.actual_comparison_square,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.identity_hom_image,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.identity_inv_image,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.compositor_hom_image,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.compositor_inv_image,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.left_naturality,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.right_naturality,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.left_unitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.right_unitor,
    ``CategoryTheory.Pseudofunctor.IsBiequivalence.ChosenInverseTests.transport_associator]
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo
    m!"unusedArguments: {declarations.size} chosen-inverse declarations passed"
