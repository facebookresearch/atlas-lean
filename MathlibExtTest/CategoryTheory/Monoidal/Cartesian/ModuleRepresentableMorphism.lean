/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRepresentableMorphism

/-!
Consumer checks for internal linear maps of morphisms between represented module presheaves, with
independent scalar and module value universes: the carrier formula on generalized points and the
identity and composition laws of the induced internal maps.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj RingObj ModObj ModuleObj

universe wM wR v u

namespace ModuleRepresentableMorphismTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R M N L : C) (A : Cᵒᵖ ⥤ RingCat.{wR}) (P Q S : PresheafOfModules.{wM} A)
  (α : (A ⋙ forget RingCat).RepresentableBy R)
  (β : (P.presheaf ⋙ forget Ab).RepresentableBy M)
  (ρ : (Q.presheaf ⋙ forget Ab).RepresentableBy N)
  (ε : (S.presheaf ⋙ forget Ab).RepresentableBy L)

example (φ : P ⟶ Q) {X : C} (x : X ⟶ M) :
    ρ.homEquiv' (x ≫ ModuleObj.representedModuleHom M N A P Q β ρ φ) =
      ((PresheafOfModules.toPresheaf A).map φ).app (op X) (β.homEquiv' x) :=
  ModuleObj.homEquiv_comp_representedModuleHom M N A P Q β ρ φ x

example (φ : P ⟶ Q) :
    letI := RingObj.ofRepresentableBy R A α
    (ModuleObj.homOfRepresentableBy R M N A P Q α β ρ φ).hom =
      ModuleObj.representedModuleHom M N A P Q β ρ φ :=
  ModuleObj.homOfRepresentableBy_hom R M N A P Q α β ρ φ

example :
    letI := RingObj.ofRepresentableBy R A α
    ModuleObj.homOfRepresentableBy R M M A P P α β β (𝟙 P) =
      𝟙 (ModuleObj.catOfRepresentableBy R M A P α β) :=
  ModuleObj.homOfRepresentableBy_id R M A P α β

example (φ : P ⟶ Q) (ψ : Q ⟶ S) :
    letI := RingObj.ofRepresentableBy R A α
    ModuleObj.homOfRepresentableBy R M L A P S α β ε (φ ≫ ψ) =
      ModuleObj.homOfRepresentableBy R M N A P Q α β ρ φ ≫
        ModuleObj.homOfRepresentableBy R N L A Q S α ρ ε ψ :=
  ModuleObj.homOfRepresentableBy_comp R M N A P Q α β ρ L S ε φ ψ

end ModuleRepresentableMorphismTest
