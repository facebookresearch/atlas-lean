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
# Additivity of finite-resolution comparisons

Zero and addition of augmented comparisons are induced by zero and addition of chain maps.
Source and target transport preserve these operations. Comparison uniqueness makes the finite-
resolution homotopy functor additive.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uQ vQ uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.FiniteResolution

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {i : P ⥤ A} [i.Additive]
variable {X₁ X₂ : A}
variable {R₁ : FiniteResolution i X₁} {R₂ : FiniteResolution i X₂}
variable {f g : X₁ ⟶ X₂}

namespace Hom

/-- The zero chain map is an augmented comparison over the zero base morphism. -/
def zero (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) :
    Hom R₁ R₂ (0 : X₁ ⟶ X₂) where
  map := 0
  augmentation_comm := by simp

/-- Add augmented comparisons by adding their chain maps and base morphisms. -/
def add (φ : Hom R₁ R₂ f) (ψ : Hom R₁ R₂ g) : Hom R₁ R₂ (f + g) where
  map := φ.map + ψ.map
  augmentation_comm := by
    simp only [CategoryTheory.Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add, φ.augmentation_comm, ψ.augmentation_comm]

/-- The zero comparison has zero chain map. -/
theorem zero_map (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) :
    (Hom.zero R₁ R₂).map = (0 : R₁.complex ⟶ R₂.complex) :=
  rfl

/-- Every component of the zero comparison is zero. -/
theorem zero_map_f (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) (n : ℕ) :
    (Hom.zero R₁ R₂).map.f n = 0 :=
  rfl

/-- The chain map of a sum is the sum of the chain maps. -/
theorem add_map (φ : Hom R₁ R₂ f) (ψ : Hom R₁ R₂ g) :
    (φ.add ψ).map = φ.map + ψ.map :=
  rfl

/-- Each component of a sum is the sum of the comparison components. -/
theorem add_map_f (φ : Hom R₁ R₂ f) (ψ : Hom R₁ R₂ g) (n : ℕ) :
    (φ.add ψ).map.f n = φ.map.f n + ψ.map.f n :=
  rfl

section SourceChange

variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {j : Q ⥤ A} [j.Additive]
variable (F : P ⥤ Q) [F.Additive] (e : F ⋙ j ≅ i)

/-- Source transport preserves zero comparisons. -/
theorem mapSource_zero (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) :
    (Hom.zero R₁ R₂).mapSource F e = Hom.zero (R₁.mapSource F e) (R₂.mapSource F e) := by
  apply Hom.ext
  change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (0 : R₁.complex ⟶ R₂.complex) = 0
  simp only [CategoryTheory.Functor.map_zero]

/-- Source transport preserves sums of comparisons. -/
theorem mapSource_add (φ : Hom R₁ R₂ f) (ψ : Hom R₁ R₂ g) :
    (φ.add ψ).mapSource F e = (φ.mapSource F e).add (ψ.mapSource F e) := by
  apply Hom.ext
  change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (φ.map + ψ.map) =
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.map +
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.map
  exact CategoryTheory.Functor.map_add (F.mapHomologicalComplex (ComplexShape.down ℕ))

end SourceChange

section TargetChange

variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {j : P ⥤ B} [j.Additive]
variable (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (e : i ⋙ H ≅ j)

/-- Target transport preserves zero comparisons after identifying the base maps. -/
theorem mapTarget_zero (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) :
    HEq ((Hom.zero R₁ R₂).mapTarget H e)
      (Hom.zero (R₁.mapTarget H e) (R₂.mapTarget H e)) :=
  Hom.hext _ _ rfl rfl (by simp only [CategoryTheory.Functor.map_zero]) HEq.rfl

/-- Target transport preserves sums after identifying the base maps. -/
theorem mapTarget_add (φ : Hom R₁ R₂ f) (ψ : Hom R₁ R₂ g) :
    HEq ((φ.add ψ).mapTarget H e) ((φ.mapTarget H e).add (ψ.mapTarget H e)) :=
  Hom.hext _ _ rfl rfl (CategoryTheory.Functor.map_add H (f := f) (g := g)) HEq.rfl

end TargetChange

end Hom

section ChosenComparisons

variable [i.Full] [i.Faithful]

/-- The chosen zero comparison is homotopic to the zero chain map. -/
def comparisonHomotopyZero (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    Homotopy (comparisonHom R₁ R₂ (0 : X₁ ⟶ X₂) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
      (R₂.complex.X n))).map
      (0 : R₁.complex ⟶ R₂.complex) :=
  comparisonHomotopy (comparisonHom R₁ R₂ (0 : X₁ ⟶ X₂) (fun n => hproj (R₁.complex.X n)) (fun n =>
    hproj (R₂.complex.X n))) (Hom.zero R₁ R₂) hproj

/-- The chosen comparison of a sum is homotopic to the sum of the chosen chain maps. -/
def comparisonHomotopyAdd (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (f g : X₁ ⟶ X₂) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    Homotopy (comparisonHom R₁ R₂ (f + g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
      (R₂.complex.X n))).map
      ((comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
        n))).map + (comparisonHom R₁ R₂ g (fun n => hproj (R₁.complex.X n)) (fun n => hproj
        (R₂.complex.X n))).map) :=
  comparisonHomotopy (comparisonHom R₁ R₂ (f + g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
    (R₂.complex.X n)))
    ((comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X n))).add
      (comparisonHom R₁ R₂ g (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X n))))
      hproj

/-- The chosen zero comparison maps to zero in the homotopy category. -/
theorem comparisonHom_quotient_zero
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom R₁ R₂ (0 : X₁ ⟶ X₂) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
          (R₂.complex.X n))).map = 0 := by
  simpa only [CategoryTheory.Functor.map_zero] using
    HomotopyCategory.eq_of_homotopy _ _ (comparisonHomotopyZero R₁ R₂ hproj)

/-- The chosen comparison of a sum maps to the sum of the quotient maps. -/
theorem comparisonHom_quotient_add
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (f g : X₁ ⟶ X₂) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom R₁ R₂ (f + g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
          n))).map =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
          (comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
            n))).map +
        (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
          (comparisonHom R₁ R₂ g (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
            n))).map := by
  simpa only [CategoryTheory.Functor.map_add] using
    HomotopyCategory.eq_of_homotopy _ _ (comparisonHomotopyAdd R₁ R₂ f g hproj)

/-- The finite-resolution homotopy functor is additive. -/
instance finiteResolutionHomotopyFunctorAdditive
    (R : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (finiteResolutionHomotopyFunctor R hproj).Additive where
  map_add {X Y f g} := comparisonHom_quotient_add (R X) (R Y) f g hproj

end ChosenComparisons

end CategoryTheory.Abelian.FiniteResolution

end
