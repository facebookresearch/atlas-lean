/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionComparisonHomotopy

/-!
# The homotopy functor of a finite-resolution family

A family of finite resolutions with projective mapped terms defines a functor to the homotopy
category of the resolving category. Its maps are augmented comparison lifts. Identity
comparisons give a natural isomorphism between two families, with identity and composition
coherence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uA vA

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.FiniteResolution

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {i : P ⥤ A} [i.Additive] [i.Full] [i.Faithful]

/-- The finite-resolution family functor, with augmented comparison maps in the homotopy category.
  -/
def finiteResolutionHomotopyFunctor (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    A ⥤ HomotopyCategory P (ComplexShape.down ℕ) where
  obj X := (HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj (R X).complex
  map {X Y} f := (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
    (comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((R
      Y).complex.X n))).map
  map_id X := comparisonHom_quotient_id (R X) hproj
  map_comp {X Y Z} f g := comparisonHom_quotient_comp (R X) (R Y) (R Z) f g hproj

/-- The functor object is the homotopy-category image of the resolving complex. -/
theorem finiteResolutionHomotopyFunctor_obj (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) (X : A) :
    (finiteResolutionHomotopyFunctor R hproj).obj X =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj (R X).complex :=
  rfl

/-- The represented complex is the supplied resolving complex. -/
theorem finiteResolutionHomotopyFunctor_obj_as (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) (X : A) :
    ((finiteResolutionHomotopyFunctor R hproj).obj X).as = (R X).complex :=
  rfl

/-- The represented terms are the resolving terms. -/
theorem finiteResolutionHomotopyFunctor_obj_X (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) (X : A) (n : ℕ) :
    ((finiteResolutionHomotopyFunctor R hproj).obj X).as.X n = (R X).complex.X n :=
  rfl

/-- The represented differentials are the resolving differentials. -/
theorem finiteResolutionHomotopyFunctor_obj_d (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) (X : A) (n m : ℕ) :
    ((finiteResolutionHomotopyFunctor R hproj).obj X).as.d n m = (R X).complex.d n m :=
  rfl

/-- The represented complex vanishes above its supplied support bound. -/
theorem finiteResolutionHomotopyFunctor_obj_isZero_above
    (R : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀))
    (X : A) (n : ℕ) (hn : (R X).bound < n) :
    IsZero (((finiteResolutionHomotopyFunctor R hproj).obj X).as.X n) :=
  (R X).isZero_above n hn

/-- The functor map is the homotopy-category image of the chosen augmented comparison. -/
theorem finiteResolutionHomotopyFunctor_map (R : ∀ X : A, FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) {X Y : A} (f : X ⟶ Y) :
    (finiteResolutionHomotopyFunctor R hproj).map f =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((R
          Y).complex.X n))).map :=
  rfl

/-- A representative of the quotient map is homotopic to the augmented comparison. -/
def finiteResolutionHomotopyFunctorMapOutHomotopy
    (R : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀))
    {X Y : A} (f : X ⟶ Y) :
    Homotopy ((finiteResolutionHomotopyFunctor R hproj).map f).out
      (comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((R
        Y).complex.X n))).map :=
  HomotopyCategory.homotopyOutMap (comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n))
    (fun n => hproj ((R Y).complex.X n))).map

/-- Identity comparisons identify the homotopy-category images of two resolutions of one object. -/
def finiteResolutionComparisonIso {X : A} (R S : FiniteResolution i X)
    (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj R.complex ≅
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj S.complex where
  hom := (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
    (comparisonHom R S (𝟙 X) (fun n => hproj (R.complex.X n)) (fun n => hproj (S.complex.X n))).map
  inv := (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
    (comparisonHom S R (𝟙 X) (fun n => hproj (S.complex.X n)) (fun n => hproj (R.complex.X n))).map
  hom_inv_id := by
    let Q := HomotopyCategory.quotient P (ComplexShape.down ℕ)
    calc
      _ = Q.map ((comparisonHom R S (𝟙 X) (fun n => hproj (R.complex.X n)) (fun n => hproj
        (S.complex.X n))).map ≫
          (comparisonHom S R (𝟙 X) (fun n => hproj (S.complex.X n)) (fun n => hproj (R.complex.X
            n))).map) :=
        (Q.map_comp _ _).symm
      _ = Q.map (𝟙 R.complex) := by
        apply HomotopyCategory.eq_of_homotopy
        have hindex := congrArg (fun t : X ⟶ X => (comparisonHom R R t (fun n => hproj (R.complex.X
          n)) (fun n => hproj (R.complex.X n))).map)
          (Category.id_comp (𝟙 X))
        exact (comparisonHomotopyComp R S R (𝟙 X) (𝟙 X) hproj).symm.trans
          ((Homotopy.ofEq hindex).trans (comparisonHomotopyId R hproj))
      _ = 𝟙 (Q.obj R.complex) := Q.map_id R.complex
  inv_hom_id := by
    let Q := HomotopyCategory.quotient P (ComplexShape.down ℕ)
    calc
      _ = Q.map ((comparisonHom S R (𝟙 X) (fun n => hproj (S.complex.X n)) (fun n => hproj
        (R.complex.X n))).map ≫
          (comparisonHom R S (𝟙 X) (fun n => hproj (R.complex.X n)) (fun n => hproj (S.complex.X
            n))).map) :=
        (Q.map_comp _ _).symm
      _ = Q.map (𝟙 S.complex) := by
        apply HomotopyCategory.eq_of_homotopy
        have hindex := congrArg (fun t : X ⟶ X => (comparisonHom S S t (fun n => hproj (S.complex.X
          n)) (fun n => hproj (S.complex.X n))).map)
          (Category.id_comp (𝟙 X))
        exact (comparisonHomotopyComp S R S (𝟙 X) (𝟙 X) hproj).symm.trans
          ((Homotopy.ofEq hindex).trans (comparisonHomotopyId S hproj))
      _ = 𝟙 (Q.obj S.complex) := Q.map_id S.complex

/-- Identity comparisons give a natural isomorphism between two finite-resolution families. -/
def finiteResolutionHomotopyFunctorComparison
    (R S : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    finiteResolutionHomotopyFunctor R hproj ≅ finiteResolutionHomotopyFunctor S hproj :=
  NatIso.ofComponents (fun X => finiteResolutionComparisonIso (R X) (S X) hproj) (by
    intro X Y f
    let Q := HomotopyCategory.quotient P (ComplexShape.down ℕ)
    change Q.map (comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj
      ((R Y).complex.X n))).map ≫
        Q.map (comparisonHom (R Y) (S Y) (𝟙 Y) (fun n => hproj ((R Y).complex.X n)) (fun n => hproj
          ((S Y).complex.X n))).map =
      Q.map (comparisonHom (R X) (S X) (𝟙 X) (fun n => hproj ((R X).complex.X n)) (fun n => hproj
        ((S X).complex.X n))).map ≫
        Q.map (comparisonHom (S X) (S Y) f (fun n => hproj ((S X).complex.X n)) (fun n => hproj ((S
          Y).complex.X n))).map
    rw [← Q.map_comp, ← Q.map_comp]
    apply HomotopyCategory.eq_of_homotopy
    have hleft : Homotopy
        ((comparisonHom (R X) (R Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((R
          Y).complex.X n))).map ≫
          (comparisonHom (R Y) (S Y) (𝟙 Y) (fun n => hproj ((R Y).complex.X n)) (fun n => hproj ((S
            Y).complex.X n))).map)
        (comparisonHom (R X) (S Y) f (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((S
          Y).complex.X n))).map := by
      have hindex := congrArg
        (fun t : X ⟶ Y => (comparisonHom (R X) (S Y) t (fun n => hproj ((R X).complex.X n)) (fun n
          => hproj ((S Y).complex.X n))).map) (Category.comp_id f)
      exact (comparisonHomotopyComp (R X) (R Y) (S Y) f (𝟙 Y) hproj).symm.trans
        (Homotopy.ofEq hindex)
    have hright : Homotopy (comparisonHom (R X) (S Y) f (fun n => hproj ((R X).complex.X n)) (fun n
      => hproj ((S Y).complex.X n))).map
        ((comparisonHom (R X) (S X) (𝟙 X) (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((S
          X).complex.X n))).map ≫
          (comparisonHom (S X) (S Y) f (fun n => hproj ((S X).complex.X n)) (fun n => hproj ((S
            Y).complex.X n))).map) := by
      have hindex := congrArg
        (fun t : X ⟶ Y => (comparisonHom (R X) (S Y) t (fun n => hproj ((R X).complex.X n)) (fun n
          => hproj ((S Y).complex.X n))).map) (Category.id_comp f)
      exact (Homotopy.ofEq hindex).symm.trans
        (comparisonHomotopyComp (R X) (S X) (S Y) (𝟙 X) f hproj)
    exact hleft.trans hright)

/-- The forward comparison component is the chosen identity comparison in the homotopy category. -/
theorem finiteResolutionHomotopyFunctorComparison_hom_app
    (R S : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀))
    (X : A) : (finiteResolutionHomotopyFunctorComparison R S hproj).hom.app X =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom (R X) (S X) (𝟙 X) (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((S
          X).complex.X n))).map :=
  rfl

/-- The inverse comparison component is the reverse identity comparison. -/
theorem finiteResolutionHomotopyFunctorComparison_inv_app
    (R S : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀))
    (X : A) : (finiteResolutionHomotopyFunctorComparison R S hproj).inv.app X =
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom (S X) (R X) (𝟙 X) (fun n => hproj ((S X).complex.X n)) (fun n => hproj ((R
          X).complex.X n))).map :=
  rfl

/-- Comparing a family with itself gives the identity natural isomorphism. -/
theorem finiteResolutionHomotopyFunctorComparison_refl
    (R : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    finiteResolutionHomotopyFunctorComparison R R hproj =
      Iso.refl (finiteResolutionHomotopyFunctor R hproj) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact comparisonHom_quotient_id (R X) hproj

/-- Family comparison is compatible with composition. -/
theorem finiteResolutionHomotopyFunctorComparison_trans
    (R S T : ∀ X : A, FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    finiteResolutionHomotopyFunctorComparison R S hproj ≪≫
        finiteResolutionHomotopyFunctorComparison S T hproj =
      finiteResolutionHomotopyFunctorComparison R T hproj := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom (R X) (S X) (𝟙 X) (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((S
          X).complex.X n))).map ≫
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
        (comparisonHom (S X) (T X) (𝟙 X) (fun n => hproj ((S X).complex.X n)) (fun n => hproj ((T
          X).complex.X n))).map =
    (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
      (comparisonHom (R X) (T X) (𝟙 X) (fun n => hproj ((R X).complex.X n)) (fun n => hproj ((T
        X).complex.X n))).map
  have hindex := congrArg
    (fun t : X ⟶ X => (comparisonHom (R X) (T X) t (fun n => hproj ((R X).complex.X n)) (fun n =>
      hproj ((T X).complex.X n))).map) (Category.id_comp (𝟙 X))
  exact (comparisonHom_quotient_comp (R X) (S X) (T X) (𝟙 X) (𝟙 X) hproj).symm.trans
    (congrArg (fun t : (R X).complex ⟶ (T X).complex =>
      (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map t) hindex)

end CategoryTheory.Abelian.FiniteResolution

end
