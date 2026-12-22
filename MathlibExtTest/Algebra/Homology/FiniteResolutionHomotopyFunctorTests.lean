/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionHomotopyFunctor

/-!
# Examples for the homotopy functor of a finite-resolution family

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uA vA

open CategoryTheory CategoryTheory.Limits

namespace FiniteResolutionHomotopyFunctorClients

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {i : P ⥤ A} [i.Additive] [i.Full] [i.Faithful]
variable (R S T : ∀ X : A, Abelian.FiniteResolution i X)
variable (hproj : ∀ P₀ : P, Projective (i.obj P₀))

example (X : A) :
    ((Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).obj X).as =
      (R X).complex :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctor_obj_as R hproj X

example (X : A) (n : ℕ) (hn : (R X).bound < n) :
    IsZero (((Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).obj X).as.X n) :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctor_obj_isZero_above R hproj X n hn

example {X Y : A} (f : X ⟶ Y) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map f =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n))
          (fun n => hproj ((R Y).complex.X n))).map :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctor_map R hproj f

example {X Y : A} (f : X ⟶ Y) :
    Homotopy ((Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map f).out
      (Abelian.FiniteResolution.comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n))
        (fun n => hproj ((R Y).complex.X n))).map :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorMapOutHomotopy R hproj f

example (X : A) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj).hom.app X =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom (R X) (S X) (𝟙 X) (fun n => hproj ((R X).complex.X
          n)) (fun n => hproj ((S X).complex.X n))).map :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison_hom_app R S hproj X

example (X : A) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj).inv.app X =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (Abelian.FiniteResolution.comparisonHom (S X) (R X) (𝟙 X) (fun n => hproj ((S X).complex.X
          n)) (fun n => hproj ((R X).complex.X n))).map :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison_inv_app R S hproj X

example {X Y : A} (f : X ⟶ Y) :
    (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj).map f ≫
        (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj).hom.app Y =
      (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj).hom.app X ≫
        (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor S hproj).map f :=
  (Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj).hom.naturality f

example : Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R R hproj =
    Iso.refl (Abelian.FiniteResolution.finiteResolutionHomotopyFunctor R hproj) :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison_refl R hproj

example : Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R S hproj ≪≫
      Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison S T hproj =
    Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison R T hproj :=
  Abelian.FiniteResolution.finiteResolutionHomotopyFunctorComparison_trans R S T hproj

end FiniteResolutionHomotopyFunctorClients

end
