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

public import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions

/-!
# Arbitrary-data clients for both normalized associative actions

Independent bicategory universes and arbitrary source/target objects remain.
The clients retain whole action Isos, both maps and inverse equations, and
unrestricted two-cell naturality of the actual canonical unit comparison.
-/

@[expose] public section

namespace MathlibExtTest.AssociativeUnitActions

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Bicategory.AssociativeUnitActions

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] {d e : M}
  (T : d ⟶ d) (unit : T ≅ 𝟙 d) (mu : T ≫ T ≅ T)
  (leftSelf : whiskerRightIso unit T ≪≫ λ_ T = mu)
  (rightSelf : whiskerLeftIso T unit ≪≫ ρ_ T = mu)

include rightSelf in
/-- Under `rightSelf : whiskerLeftIso T unit ≪≫ ρ_ T = mu`, an invertible
left action associative for `mu` has hom `unit.hom ▷ F ≫ (λ_ F).hom`. -/
theorem left_hom (F : d ⟶ e) (action : T ≫ F ≅ F)
    (assoc : whiskerRightIso mu F ≪≫ action =
      α_ T T F ≪≫ whiskerLeftIso T action ≪≫ action) :
    action.hom = unit.hom ▷ F ≫ (λ_ F).hom :=
  congrArg Iso.hom (leftAction_unique T unit mu rightSelf F action assoc)

include rightSelf in
/-- The same entire left action retains the reverse chronological inverse map. -/
theorem left_inv (F : d ⟶ e) (action : T ≫ F ≅ F)
    (assoc : whiskerRightIso mu F ≪≫ action =
      α_ T T F ≪≫ whiskerLeftIso T action ≪≫ action) :
    action.inv = (λ_ F).inv ≫ unit.inv ▷ F :=
  congrArg Iso.inv (leftAction_unique T unit mu rightSelf F action assoc)

include leftSelf in
/-- Under `leftSelf : whiskerRightIso unit T ≪≫ λ_ T = mu`, an invertible
right action associative for `mu` has hom `F ◁ unit.hom ≫ (ρ_ F).hom`. -/
theorem right_hom (F : e ⟶ d) (action : F ≫ T ≅ F)
    (assoc : α_ F T T ≪≫ whiskerLeftIso F mu ≪≫ action =
      whiskerRightIso action T ≪≫ action) :
    action.hom = F ◁ unit.hom ≫ (ρ_ F).hom :=
  congrArg Iso.hom (rightAction_unique T unit mu leftSelf F action assoc)

include leftSelf in
/-- The same entire right action retains the reverse chronological inverse map. -/
theorem right_inv (F : e ⟶ d) (action : F ≫ T ≅ F)
    (assoc : α_ F T T ≪≫ whiskerLeftIso F mu ≪≫ action =
      whiskerRightIso action T ≪≫ action) :
    action.inv = (ρ_ F).inv ≫ F ◁ unit.inv :=
  congrArg Iso.inv (rightAction_unique T unit mu leftSelf F action assoc)

/-- The actual whole left functor comparison retains its exact original component. -/
theorem left_component (F : d ⟶ e) :
    (leftFunctorIso T unit).app F = leftCanonical T unit F := rfl

/-- The actual whole right functor comparison retains its exact original component. -/
theorem right_component (F : e ⟶ d) :
    (rightFunctorIso T unit).app F = rightCanonical T unit F := rfl

/-- All noninvertible left parameter maps retain the whole forward naturality equation. -/
theorem left_naturality {F G : d ⟶ e} (eta : F ⟶ G) :
    T ◁ eta ≫ (leftCanonical T unit G).hom = (leftCanonical T unit F).hom ≫ eta :=
  (leftFunctorIso T unit).hom.naturality eta

/-- All noninvertible left parameter maps retain the complete inverse naturality equation. -/
theorem left_inv_naturality {F G : d ⟶ e} (eta : F ⟶ G) :
    eta ≫ (leftCanonical T unit G).inv = (leftCanonical T unit F).inv ≫ T ◁ eta :=
  (leftFunctorIso T unit).inv.naturality eta

/-- All noninvertible right parameter maps retain the whole forward naturality equation. -/
theorem right_naturality {F G : e ⟶ d} (eta : F ⟶ G) :
    eta ▷ T ≫ (rightCanonical T unit G).hom = (rightCanonical T unit F).hom ≫ eta :=
  (rightFunctorIso T unit).hom.naturality eta

/-- All noninvertible right parameter maps retain the complete inverse naturality equation. -/
theorem right_inv_naturality {F G : e ⟶ d} (eta : F ⟶ G) :
    eta ≫ (rightCanonical T unit G).inv = (rightCanonical T unit F).inv ≫ eta ▷ T :=
  (rightFunctorIso T unit).inv.naturality eta

/-- Both complete left inverse equations retain the original composed map and its inverse. -/
theorem left_inverse_faces (F : d ⟶ e) :
    (leftCanonical T unit F).hom ≫ (leftCanonical T unit F).inv = 𝟙 (T ≫ F) ∧
      (leftCanonical T unit F).inv ≫ (leftCanonical T unit F).hom = 𝟙 F :=
  ⟨(leftCanonical T unit F).hom_inv_id, (leftCanonical T unit F).inv_hom_id⟩

/-- Both complete right inverse equations retain the original composed map and its inverse. -/
theorem right_inverse_faces (F : e ⟶ d) :
    (rightCanonical T unit F).hom ≫ (rightCanonical T unit F).inv = 𝟙 (F ≫ T) ∧
      (rightCanonical T unit F).inv ≫ (rightCanonical T unit F).hom = 𝟙 F :=
  ⟨(rightCanonical T unit F).hom_inv_id, (rightCanonical T unit F).inv_hom_id⟩

include unit in
/-- Faithful left transport reflects equality of arbitrary two-cells, without invertibility. -/
theorem left_reflect {F G : d ⟶ e} (eta theta : F ⟶ G) (h : T ◁ eta = T ◁ theta) : eta = theta :=
  (leftFullyFaithful (e := e) T unit).map_injective h

include unit in
/-- Faithful right transport reflects equality of arbitrary two-cells, without invertibility. -/
theorem right_reflect {F G : e ⟶ d} (eta theta : F ⟶ G) (h : eta ▷ T = theta ▷ T) : eta = theta :=
  (rightFullyFaithful (e := e) T unit).map_injective h

end MathlibExtTest.AssociativeUnitActions
