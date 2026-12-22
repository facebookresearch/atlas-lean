/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionHomAdditive

/-!
# Examples for additivity of finite-resolution comparisons

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uQ vQ uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace FiniteResolutionHomAdditiveClients

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {i : P ⥤ A} [i.Additive]
variable {X₁ X₂ : A}
variable {R₁ : Abelian.FiniteResolution i X₁} {R₂ : Abelian.FiniteResolution i X₂}
variable {f g : X₁ ⟶ X₂}
variable (φ : Abelian.FiniteResolution.Hom R₁ R₂ f)
variable (ψ : Abelian.FiniteResolution.Hom R₁ R₂ g)

example : (Abelian.FiniteResolution.Hom.zero R₁ R₂).map =
    (0 : R₁.complex ⟶ R₂.complex) :=
  Abelian.FiniteResolution.Hom.zero_map R₁ R₂

example : (φ.add ψ).map = φ.map + ψ.map :=
  φ.add_map ψ

example : (i.mapHomologicalComplex (ComplexShape.down ℕ)).map (φ.add ψ).map ≫
      R₂.augmentation = R₁.augmentation ≫ (ChainComplex.single₀ A).map (f + g) :=
  (φ.add ψ).augmentation_comm

example {j : Q ⥤ A} [j.Additive] (F : P ⥤ Q) [F.Additive] (e : F ⋙ j ≅ i) :
    (φ.add ψ).mapSource F e = (φ.mapSource F e).add (ψ.mapSource F e) :=
  φ.mapSource_add F e ψ

example {j : P ⥤ B} [j.Additive]
    (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (e : i ⋙ H ≅ j) :
    HEq ((φ.add ψ).mapTarget H e) ((φ.mapTarget H e).add (ψ.mapTarget H e)) :=
  φ.mapTarget_add H e ψ

section ChosenComparisons

variable [i.Full] [i.Faithful] (hproj : ∀ P₀ : P, Projective (i.obj P₀))

example : (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
      (Abelian.FiniteResolution.comparisonHom R₁ R₂ (0 : X₁ ⟶ X₂) (fun n => hproj (R₁.complex.X n))
        (fun n => hproj (R₂.complex.X n))).map = 0 :=
  Abelian.FiniteResolution.comparisonHom_quotient_zero R₁ R₂ hproj

example : (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
      (Abelian.FiniteResolution.comparisonHom R₁ R₂ (f + g) (fun n => hproj (R₁.complex.X n)) (fun n
        => hproj (R₂.complex.X n))).map =
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n =>
          hproj (R₂.complex.X n))).map +
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom R₁ R₂ g (fun n => hproj (R₁.complex.X n)) (fun n =>
          hproj (R₂.complex.X n))).map :=
  Abelian.FiniteResolution.comparisonHom_quotient_add R₁ R₂ f g hproj

variable (R : ∀ X : A, Abelian.FiniteResolution i X)

example : (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).Additive :=
  inferInstance

example :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).PreservesZeroMorphisms :=
  inferInstance

example {X Y : A} (f g : X ⟶ Y) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map (f + g) =
      (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map f +
        (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map g :=
  CategoryTheory.Functor.map_add
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj)

end ChosenComparisons

end FiniteResolutionHomAdditiveClients

end
