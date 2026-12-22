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
# Homotopies between augmented finite-resolution comparisons

For a fully faithful resolving functor, two augmented lifts of the same morphism are homotopic
when the mapped resolution terms are projective. The resulting uniqueness gives identity and
composition laws in the homotopy category, together with source and target transport laws.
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
variable {X₁ X₂ X₃ : A}
variable {R₁ : FiniteResolution i X₁} {R₂ : FiniteResolution i X₂}
variable {R₃ : FiniteResolution i X₃}
variable {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}

/-- Two augmented lifts of the same morphism are homotopic when their mapped terms are projective.
  -/
def comparisonHomotopyOfProjectiveTerms [i.Full] [i.Faithful]
    (φ ψ : Hom R₁ R₂ f)
    (h₁ : ∀ n : ℕ, Projective (i.obj (R₁.complex.X n)))
    (h₂ : ∀ n : ℕ, Projective (i.obj (R₂.complex.X n))) :
    Homotopy φ.map ψ.map := by
  let Q₁ : ProjectiveResolution X₁ :=
    { complex := R₁.mappedComplex
      projective := h₁
      π := R₁.augmentation
      quasiIso := R₁.quasiIso }
  let Q₂ : ProjectiveResolution X₂ :=
    { complex := R₂.mappedComplex
      projective := h₂
      π := R₂.augmentation
      quasiIso := R₂.quasiIso }
  apply i.preimageHomotopy
  exact ProjectiveResolution.liftHomotopy f (P := Q₁) (Q := Q₂)
    ((i.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.map)
    ((i.mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.map)
    φ.augmentation_comm ψ.augmentation_comm

/-- Two augmented lifts are homotopic when all mapped resolving objects are projective. -/
def comparisonHomotopy [i.Full] [i.Faithful] (φ ψ : Hom R₁ R₂ f)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) : Homotopy φ.map ψ.map :=
  comparisonHomotopyOfProjectiveTerms φ ψ
    (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X n))

/-- The chosen identity comparison is homotopic to the identity chain map. -/
def comparisonHomotopyId [i.Full] [i.Faithful] (R : FiniteResolution i X₁)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    Homotopy (comparisonHom R R (𝟙 X₁) (fun n => hproj (R.complex.X n)) (fun n => hproj (R.complex.X
      n))).map (𝟙 R.complex) :=
  comparisonHomotopy (comparisonHom R R (𝟙 X₁) (fun n => hproj (R.complex.X n)) (fun n => hproj
    (R.complex.X n))) (Hom.id R) hproj

/-- The chosen comparison of a composite is homotopic to the composite of the chosen comparisons. -/
def comparisonHomotopyComp [i.Full] [i.Faithful]
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (R₃ : FiniteResolution i X₃) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    Homotopy (comparisonHom R₁ R₃ (f ≫ g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
      (R₃.complex.X n))).map
      ((comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
        n))).map ≫ (comparisonHom R₂ R₃ g (fun n => hproj (R₂.complex.X n)) (fun n => hproj
        (R₃.complex.X n))).map) :=
  comparisonHomotopy (comparisonHom R₁ R₃ (f ≫ g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj
    (R₃.complex.X n)))
    ((comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
      n))).comp (comparisonHom R₂ R₃ g (fun n => hproj (R₂.complex.X n)) (fun n => hproj
      (R₃.complex.X n)))) hproj

/-- The identity comparison maps to the identity in the homotopy category. -/
theorem comparisonHom_quotient_id [i.Full] [i.Faithful] (R : FiniteResolution i X₁)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom R R (𝟙 X₁) (fun n => hproj (R.complex.X n)) (fun n => hproj (R.complex.X
          n))).map =
      𝟙 ((HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj R.complex) := by
  simpa only [CategoryTheory.Functor.map_id] using
    HomotopyCategory.eq_of_homotopy _ _ (comparisonHomotopyId R hproj)

/-- Chosen comparisons preserve composition in the homotopy category. -/
theorem comparisonHom_quotient_comp [i.Full] [i.Faithful]
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (R₃ : FiniteResolution i X₃) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom R₁ R₃ (f ≫ g) (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₃.complex.X
          n))).map =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
          (comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n => hproj (R₂.complex.X
            n))).map ≫
        (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
          (comparisonHom R₂ R₃ g (fun n => hproj (R₂.complex.X n)) (fun n => hproj (R₃.complex.X
            n))).map := by
  simpa only [CategoryTheory.Functor.map_comp] using
    HomotopyCategory.eq_of_homotopy _ _ (comparisonHomotopyComp R₁ R₂ R₃ f g hproj)

section SourceChange

variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {j : Q ⥤ A} [j.Additive]
variable (F : P ⥤ Q) [F.Additive] (e : F ⋙ j ≅ i)

/-- Apply the additive source functor to a homotopy between augmented comparisons. -/
def Hom.mapSourceHomotopy (φ ψ : Hom R₁ R₂ f) (h : Homotopy φ.map ψ.map) :
    Homotopy (φ.mapSource F e).map (ψ.mapSource F e).map :=
  F.mapHomotopy h

/-- Source transport applies the source functor to each homotopy component. -/
theorem Hom.mapSourceHomotopy_hom (φ ψ : Hom R₁ R₂ f) (h : Homotopy φ.map ψ.map)
    (n m : ℕ) : (Hom.mapSourceHomotopy F e φ ψ h).hom n m = F.map (h.hom n m) :=
  rfl

/-- The source compatibility isomorphism transports projectivity of a mapped resolution term. -/
theorem mapSource_projective_term (R : FiniteResolution i X₁) (n : ℕ)
    (h : Projective (i.obj (R.complex.X n))) :
    Projective (j.obj ((R.mapSource F e).complex.X n)) :=
  Projective.of_iso (e.app (R.complex.X n)).symm h

/-- Compare a source-transported augmented lift with another lift using mapped term projectivity. -/
def sourceComparisonHomotopy [j.Full] [j.Faithful]
    (φ : Hom R₁ R₂ f) (ψ : Hom (R₁.mapSource F e) (R₂.mapSource F e) f)
    (h₁ : ∀ n : ℕ, Projective (i.obj (R₁.complex.X n)))
    (h₂ : ∀ n : ℕ, Projective (i.obj (R₂.complex.X n))) :
    Homotopy (φ.mapSource F e).map ψ.map :=
  comparisonHomotopyOfProjectiveTerms (φ.mapSource F e) ψ
    (fun n => mapSource_projective_term F e R₁ n (h₁ n))
    (fun n => mapSource_projective_term F e R₂ n (h₂ n))

/-- Source transport of a chosen comparison is homotopic to the comparison of the transported
resolutions. -/
def comparisonHomotopySourceChange [i.Full] [i.Faithful] [j.Full] [j.Faithful]
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) (f : X₁ ⟶ X₂)
    (hprojP : ∀ P₀ : P, Projective (i.obj P₀))
    (hprojQ : ∀ Q₀ : Q, Projective (j.obj Q₀)) :
    Homotopy ((comparisonHom R₁ R₂ f (fun n => hprojP (R₁.complex.X n)) (fun n => hprojP
      (R₂.complex.X n))).mapSource F e).map
      (comparisonHom (R₁.mapSource F e) (R₂.mapSource F e) f (fun n => hprojQ ((R₁.mapSource F
        e).complex.X n)) (fun n => hprojQ ((R₂.mapSource F e).complex.X n))).map :=
  sourceComparisonHomotopy F e (comparisonHom R₁ R₂ f (fun n => hprojP (R₁.complex.X n)) (fun n =>
    hprojP (R₂.complex.X n)))
    (comparisonHom (R₁.mapSource F e) (R₂.mapSource F e) f (fun n => hprojQ ((R₁.mapSource F
      e).complex.X n)) (fun n => hprojQ ((R₂.mapSource F e).complex.X n)))
    (fun n => hprojP (R₁.complex.X n)) (fun n => hprojP (R₂.complex.X n))

end SourceChange

section TargetChange

variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {j : P ⥤ B} [j.Additive]
variable (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (e : i ⋙ H ≅ j)

/-- Target transport retains a homotopy between resolving chain maps. -/
def Hom.mapTargetHomotopy (φ ψ : Hom R₁ R₂ f) (h : Homotopy φ.map ψ.map) :
    Homotopy (φ.mapTarget H e).map (ψ.mapTarget H e).map :=
  h

/-- Target transport retains every homotopy component. -/
theorem Hom.mapTargetHomotopy_hom (φ ψ : Hom R₁ R₂ f) (h : Homotopy φ.map ψ.map)
    (n m : ℕ) : (Hom.mapTargetHomotopy H e φ ψ h).hom n m = h.hom n m :=
  rfl

/-- Compare a target-transported augmented lift with another lift using mapped term projectivity. -/
def targetComparisonHomotopy [j.Full] [j.Faithful]
    (φ : Hom R₁ R₂ f)
    (ψ : Hom (R₁.mapTarget H e) (R₂.mapTarget H e) (H.map f))
    (h₁ : ∀ n : ℕ, Projective (j.obj (R₁.complex.X n)))
    (h₂ : ∀ n : ℕ, Projective (j.obj (R₂.complex.X n))) :
    Homotopy (φ.mapTarget H e).map ψ.map :=
  comparisonHomotopyOfProjectiveTerms (φ.mapTarget H e) ψ h₁ h₂

/-- Target transport of a chosen comparison is homotopic to the comparison of the transported
resolutions. -/
def comparisonHomotopyTargetChange [i.Full] [i.Faithful] [j.Full] [j.Faithful]
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂) (f : X₁ ⟶ X₂)
    (hprojA : ∀ P₀ : P, Projective (i.obj P₀))
    (hprojB : ∀ P₀ : P, Projective (j.obj P₀)) :
    Homotopy ((comparisonHom R₁ R₂ f (fun n => hprojA (R₁.complex.X n)) (fun n => hprojA
      (R₂.complex.X n))).mapTarget H e).map
      (comparisonHom (R₁.mapTarget H e) (R₂.mapTarget H e) (H.map f) (fun n => hprojB ((R₁.mapTarget
        H e).complex.X n)) (fun n => hprojB ((R₂.mapTarget H e).complex.X n))).map :=
  targetComparisonHomotopy H e (comparisonHom R₁ R₂ f (fun n => hprojA (R₁.complex.X n)) (fun n =>
    hprojA (R₂.complex.X n)))
    (comparisonHom (R₁.mapTarget H e) (R₂.mapTarget H e) (H.map f) (fun n => hprojB ((R₁.mapTarget H
      e).complex.X n)) (fun n => hprojB ((R₂.mapTarget H e).complex.X n)))
    (fun n => hprojB (R₁.complex.X n)) (fun n => hprojB (R₂.complex.X n))

end TargetChange

end CategoryTheory.Abelian.FiniteResolution

end
