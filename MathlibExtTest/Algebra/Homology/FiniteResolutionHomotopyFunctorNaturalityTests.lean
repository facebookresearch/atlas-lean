/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionHomotopyFunctorNaturality

/-!
# Examples for naturality of finite-resolution homotopy functors

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uQ vQ uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace FiniteResolutionHomotopyFunctorNaturalityClients

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {i : P ⥤ A} [i.Additive] [i.Full] [i.Faithful]
variable {j : Q ⥤ B} [j.Additive] [j.Full] [j.Faithful]
variable (F : P ⥤ Q) [F.Additive] (H : A ⥤ B) [H.Additive] [H.PreservesHomology]
variable (e : i ⋙ H ≅ F ⋙ j)
variable (R : ∀ X : A, Abelian.FiniteResolution i X)
variable (S : ∀ Y : B, Abelian.FiniteResolution j Y)
variable (hprojP : ∀ P₀ : P, Projective (i.obj P₀))
variable (hprojQ : ∀ Q₀ : Q, Projective (j.obj Q₀))

example : Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hprojP ⋙
      F.mapHomotopyCategory (ComplexShape.down ℕ) ≅
    H ⋙ Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hprojQ :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality F H e R S hprojP hprojQ

example (X : A) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
      F H e R S hprojP hprojQ).hom.app X =
    (F.mapHomotopyCategoryFactors (ComplexShape.down ℕ)).hom.app ((R X).complex) ≫
      (HomotopyCategory.quotient Q (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom (((R X).mapTarget H e).mapSource F (Iso.refl (F ⋙
          j))) (S (H.obj X)) (𝟙 (H.obj X)) (fun n => hprojQ ((((R X).mapTarget H e).mapSource F
          (Iso.refl (F ⋙ j))).complex.X n)) (fun n => hprojQ ((S (H.obj X)).complex.X n))).map :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality_hom_app
    F H e R S hprojP hprojQ X

example {X Y : A} (f : X ⟶ Y) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hprojP ⋙
        F.mapHomotopyCategory (ComplexShape.down ℕ)).map f ≫
      (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
        F H e R S hprojP hprojQ).hom.app Y =
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
        F H e R S hprojP hprojQ).hom.app X ≫
      (H ⋙ Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hprojQ).map f :=
  (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
    F H e R S hprojP hprojQ).hom.naturality f

example {X Y : A} (f : X ⟶ Y) :
    (H ⋙ Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hprojQ).map f ≫
      (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
        F H e R S hprojP hprojQ).inv.app Y =
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
        F H e R S hprojP hprojQ).inv.app X ≫
      (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hprojP ⋙
        F.mapHomotopyCategory (ComplexShape.down ℕ)).map f :=
  (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality
    F H e R S hprojP hprojQ).inv.naturality f

example (X : A) (n : ℕ) (hn : (R X).bound < n) :
    IsZero (((Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hprojP ⋙
      F.mapHomotopyCategory (ComplexShape.down ℕ)).obj X).as.X n) :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality_source_isZero_above
    F R hprojP X n hn

example (X : A) (n : ℕ) (hn : (S (H.obj X)).bound < n) :
    IsZero (((H ⋙
      Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hprojQ).obj X).as.X n) :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorNaturality_target_isZero_above
    H S hprojQ X n hn

example : (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hprojP ⋙
    F.mapHomotopyCategory (ComplexShape.down ℕ)).Additive :=
  inferInstance

example : (H ⋙ Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hprojQ).Additive :=
  inferInstance

end FiniteResolutionHomotopyFunctorNaturalityClients

end
