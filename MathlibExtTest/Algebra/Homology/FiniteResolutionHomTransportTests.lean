/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionHomTransport

/-!
# Examples for transport of augmented finite-resolution comparisons

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uQ vQ uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace FiniteResolutionHomTransportClients

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {i : P ⥤ A} [i.Additive] {j : Q ⥤ A} [j.Additive]
variable {k : Q ⥤ B} [k.Additive]
variable {X₁ X₂ X₃ : A}
variable {R₁ : Abelian.FiniteResolution i X₁} {R₂ : Abelian.FiniteResolution i X₂}
variable {R₃ : Abelian.FiniteResolution i X₃}
variable {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
variable (φ : Abelian.FiniteResolution.Hom R₁ R₂ f)
variable (ψ : Abelian.FiniteResolution.Hom R₂ R₃ g)
variable (F : P ⥤ Q) [F.Additive] (eF : F ⋙ j ≅ i)

example (n : ℕ) : (φ.mapSource F eF).map.f n = F.map (φ.map.f n) :=
  φ.mapSource_map_f F eF n

example :
    (j.mapHomologicalComplex (ComplexShape.down ℕ)).map (φ.mapSource F eF).map ≫
        (R₂.mapSource F eF).augmentation =
      (R₁.mapSource F eF).augmentation ≫ (ChainComplex.single₀ A).map f :=
  (φ.mapSource F eF).augmentation_comm

example : (Abelian.FiniteResolution.Hom.id R₁).mapSource F eF =
    Abelian.FiniteResolution.Hom.id (R₁.mapSource F eF) :=
  Abelian.FiniteResolution.Hom.mapSource_id F eF R₁

example : (φ.comp ψ).mapSource F eF = (φ.mapSource F eF).comp (ψ.mapSource F eF) :=
  φ.mapSource_comp F eF ψ

section TargetChange

variable {j' : P ⥤ B} [j'.Additive]
variable (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (eH : i ⋙ H ≅ j')

example (n : ℕ) : (φ.mapTarget H eH).map.f n = φ.map.f n :=
  φ.mapTarget_map_f H eH n

example :
    (j'.mapHomologicalComplex (ComplexShape.down ℕ)).map (φ.mapTarget H eH).map ≫
        (R₂.mapTarget H eH).augmentation =
      (R₁.mapTarget H eH).augmentation ≫ (ChainComplex.single₀ B).map (H.map f) :=
  (φ.mapTarget H eH).augmentation_comm

example : HEq ((Abelian.FiniteResolution.Hom.id R₁).mapTarget H eH)
    (Abelian.FiniteResolution.Hom.id (R₁.mapTarget H eH)) :=
  Abelian.FiniteResolution.Hom.mapTarget_id H eH R₁

example : HEq ((φ.comp ψ).mapTarget H eH)
    ((φ.mapTarget H eH).comp (ψ.mapTarget H eH)) :=
  φ.mapTarget_comp H eH ψ

end TargetChange

section Interchange

variable (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (eH : j ⋙ H ≅ k)

example : (R₁.mapSource F eF).mapTarget H eH =
    (R₁.mapTarget H
      (Abelian.FiniteResolution.sourceTargetCompatibility F H eF eH)).mapSource F
        (Iso.refl (F ⋙ k)) :=
  Abelian.FiniteResolution.mapSourceTarget_eq F H eF eH R₁

example : HEq ((φ.mapSource F eF).mapTarget H eH)
    ((φ.mapTarget H
      (Abelian.FiniteResolution.sourceTargetCompatibility F H eF eH)).mapSource F
        (Iso.refl (F ⋙ k))) :=
  φ.mapSourceTarget F H eF eH

end Interchange

end FiniteResolutionHomTransportClients

end
