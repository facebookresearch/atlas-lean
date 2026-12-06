/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Cohesive.Modal.Absolute
import MathlibExt.CategoryTheory.Cohesive.WithLeftExactModality
import MathlibExt.CategoryTheory.Adjunction.AdjacentBeta
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Tests of the cohesive adjoint string

The arrow category realizes the adjoint-string data: pieces take the target, global sections take
the source, discrete objects are identity arrows, and codiscrete objects are terminal arrows.
The tests retain arbitrary and independent category universes. No topos or closedness is used.
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace CategoryTheory.Cohesive.BasicTests

section UniverseAndTranspose

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D}

-- Both directions of the transpose are tested without any cohesive assumptions.
example (q : F ⊣ G) (p : G ⊣ H) {X Y : C} (g : X ⟶ G.obj (H.obj Y)) :
    q.unit.app X ≫ ((q.comp p).homEquiv X Y).symm g = g ≫ p.counit.app Y := by
  simpa only [Equiv.apply_symm_apply] using
    (Adjunction.adjacent_homEquiv_comp_counit q p (((q.comp p).homEquiv X Y).symm g)).symm

example (q : F ⊣ G) (p : G ⊣ H) {X Y Z : C}
    (f : G.obj (F.obj X) ⟶ Y) (h : Y ⟶ Z) :
    (q.comp p).homEquiv X Z (f ≫ h) ≫ p.counit.app Z = q.unit.app X ≫ f ≫ h := by
  simpa only [Category.assoc] using
    Adjunction.adjacent_homEquiv_comp_counit q p (f ≫ h)

end UniverseAndTranspose

section ArrowModel

variable (C : Type u) [Category.{v} C]

def diagonal : C ⥤ Arrow C where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

def targetDiagonalAdj : (Arrow.rightFunc : Arrow C ⥤ C) ⊣ diagonal C where
  unit :=
    { app X := Arrow.homMk X.hom (𝟙 _) (by simp [diagonal])
      naturality := by
        intro X Y f
        ext
        · change f.left ≫ Y.hom = X.hom ≫ f.right
          exact f.w
        · simp [diagonal] }
  counit := 𝟙 _
  left_triangle_components X := by simp [diagonal]
  right_triangle_components X := by ext <;> simp [diagonal]

def diagonalSourceAdj : diagonal C ⊣ (Arrow.leftFunc : Arrow C ⥤ C) where
  unit := 𝟙 _
  counit :=
    { app X := Arrow.homMk (𝟙 _) X.hom (by simp [diagonal])
      naturality := by
        intro X Y f
        ext
        · simp [diagonal]
        · change f.left ≫ Y.hom = X.hom ≫ f.right
          exact f.w }
  left_triangle_components X := by ext <;> simp [diagonal]
  right_triangle_components X := by simp [diagonal]

def diagonalFullyFaithful : (diagonal C).FullyFaithful where
  preimage f := f.left
  map_preimage f := by
    ext
    · rfl
    · simpa [diagonal] using f.w

variable [HasInitial C] [HasTerminal C]

noncomputable def initialArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)

noncomputable def terminalArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)

noncomputable def initialTargetAdj : initialArrow C ⊣ (Arrow.rightFunc : Arrow C ⥤ C) where
  unit := 𝟙 _
  counit :=
    { app X := Arrow.homMk (initial.to X.left) (𝟙 _) (initial.hom_ext _ _)
      naturality := by
        intro X Y f
        ext
        · exact initial.hom_ext _ _
        · simp [initialArrow] }
  left_triangle_components X := by
    ext
    · exact initial.hom_ext _ _
    · simp [initialArrow]
  right_triangle_components X := by simp [initialArrow]

noncomputable def sourceTerminalAdj : (Arrow.leftFunc : Arrow C ⥤ C) ⊣ terminalArrow C where
  unit :=
    { app X := Arrow.homMk (𝟙 _) (terminal.from X.right) (terminal.hom_ext _ _)
      naturality := by
        intro X Y f
        ext
        · simp [terminalArrow]
        · exact terminal.hom_ext _ _ }
  counit := 𝟙 _
  left_triangle_components X := by simp [terminalArrow]
  right_triangle_components X := by
    ext
    · simp [terminalArrow]
    · exact terminal.hom_ext _ _

@[instance_reducible]
noncomputable def arrowCohesiveStructure : CohesiveStructure (Arrow C) C := by
  letI : (Arrow.rightFunc : Arrow C ⥤ C).IsRightAdjoint := (initialTargetAdj C).isRightAdjoint
  exact
    { adjointString :=
        { pieces := Arrow.rightFunc
          discrete := diagonal C
          globalSections := Arrow.leftFunc
          codiscrete := terminalArrow C
          adjunctions :=
            { adj₁ := targetDiagonalAdj C
              adj₂ := diagonalSourceAdj C
              adj₃ := sourceTerminalAdj C } }
      preservesFiniteProducts_π₀ := inferInstance
      fullyFaithfulDisc := diagonalFullyFaithful C }

local instance : CohesiveStructure (Arrow C) C := arrowCohesiveStructure C

-- The modal carrier records the correct endpoint; this fixture does not identify source and target.
example (X : Arrow C) : (shape (Arrow C) C).obj X = Arrow.mk (𝟙 X.right) := rfl
example (X : Arrow C) : (flat (Arrow C) C).obj X = Arrow.mk (𝟙 X.left) := rfl
example (X : Arrow C) : (sharp (Arrow C) C).obj X = Arrow.mk (terminal.from X.left) := rfl

-- The primitive modal maps remain the actual source arrow and endpoint identities.
example (X : Arrow C) : ((shape (Arrow C) C).η.app X).left = X.hom := rfl
example (X : Arrow C) : ((shape (Arrow C) C).η.app X).right = 𝟙 X.right := rfl
example (X : Arrow C) : ((flat (Arrow C) C).ε.app X).left = 𝟙 X.left := rfl
example (X : Arrow C) : ((flat (Arrow C) C).ε.app X).right = X.hom := rfl
example (X : Arrow C) : ((sharp (Arrow C) C).η.app X).left = 𝟙 X.left := rfl
example (X : Arrow C) : ((sharp (Arrow C) C).η.app X).right = terminal.from X.right := rfl

example {X Y : Arrow C} (f : (shape (Arrow C) C).obj X ⟶ Y) :
    ((shapeFlatAdj (Arrow C) C).homEquiv X Y f ≫ (flat (Arrow C) C).ε.app Y).left =
      X.hom ≫ f.left := by
  exact congrArg Arrow.Hom.left
    (Adjunction.adjacent_homEquiv_comp_counit
      (CohesiveStructure.π₀DiscAdj (C := Arrow C) (D := C))
      (CohesiveStructure.discΓAdj (C := Arrow C) (D := C)) f)

-- Shape fixes exactly the isomorphism arrows. In particular, arbitrary arrows are not discrete.
example (X : Arrow C) : IsIso ((shape (Arrow C) C).η.app X) ↔ IsIso X.hom := by
  constructor
  · intro h
    let := h
    exact Arrow.isIso_left ((shape (Arrow C) C).η.app X)
  · intro h
    let := h
    let : IsIso (((shape (Arrow C) C).η.app X).left) := h
    let : IsIso (((shape (Arrow C) C).η.app X).right) := by
      change IsIso (𝟙 X.right)
      infer_instance
    exact Arrow.isIso_of_isIso_left_of_isIso_right _

-- Both adjunctions identify the same locus using their actual units and counits.
example (X : Arrow C) :
    IsIso ((shape (Arrow C) C).η.app X) ↔ IsIso ((flat (Arrow C) C).ε.app X) :=
  shapeFixed_iff_flatFixed (Arrow C) C X

example (X : Arrow C) :
    (shape (Arrow C) C).η.app ((flat (Arrow C) C).obj X) ≫
        (shapeFlatAbsorptionIso (Arrow C) C).hom.app X = 𝟙 _ := by
  rw [← shapeFlatAbsorptionIso_inv_app]
  exact Iso.inv_hom_id_app _ _

example (X : Arrow C) :
    (flat (Arrow C) C).ε.app ((shape (Arrow C) C).obj X) ≫
        (flatShapeAbsorptionIso (Arrow C) C).inv.app X = 𝟙 _ := by
  rw [← flatShapeAbsorptionIso_hom_app]
  exact Iso.hom_inv_id_app _ _

example (X : Arrow C) : IsIso ((sharp (Arrow C) C).map ((flat (Arrow C) C).ε.app X)) :=
  inferInstance

example (X : Arrow C) : IsIso ((flat (Arrow C) C).map ((sharp (Arrow C) C).η.app X)) :=
  inferInstance

-- The compatibility map commutes with every arrow between parameter objects.
example {X Y : Arrow C} (f : X ⟶ Y) :
    (sharp (Arrow C) C).map ((flat (Arrow C) C).map f) ≫
        (sharp (Arrow C) C).map ((flat (Arrow C) C).ε.app Y) =
      (sharp (Arrow C) C).map ((flat (Arrow C) C).ε.app X) ≫
        (sharp (Arrow C) C).map f := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (sharp (Arrow C) C).map ((flat (Arrow C) C).ε.naturality f)

-- Sharp's left-exact presentation retains the complete primitive functor and unit.
example : (sharpModality (Arrow C) C).functor = (sharp (Arrow C) C).toFunctor := rfl
example : (sharpModality (Arrow C) C).unit = (sharp (Arrow C) C).η := rfl
example : PreservesFiniteLimits (sharpModality (Arrow C) C).functor := inferInstance
example : IsIso (sharpModality (Arrow C) C).toMonad.μ := inferInstance

-- The bundle pairs cohesion with any chosen left-exact modality.
example (M : LeftExactModality (Arrow C)) :
    letI : CohesiveWithLeftExactModality (Arrow C) C :=
      { toCohesiveStructure := arrowCohesiveStructure C
        modality := M }
    CohesiveWithLeftExactModality.modality (C := Arrow C) (D := C) = M := rfl

end ArrowModel

namespace SharpBoundary

local instance : CohesiveStructure (Arrow (Type u)) (Type u) :=
  arrowCohesiveStructure (Type u)

def emptyArrow : Arrow (Type u) := Arrow.mk (𝟙 PEmpty.{u + 1})

def emptyArrowIsInitial : IsInitial emptyArrow :=
  IsInitial.ofUniqueHom
    (fun Y ↦ Arrow.homMk (↾fun x ↦ PEmpty.elim x) (↾fun x ↦ PEmpty.elim x)
      (by ext x; exact PEmpty.elim x))
    (by intro Y f; ext x <;> exact PEmpty.elim x)

-- The sharp image of this initial arrow has a terminal right endpoint. A map back would
-- send an element of the terminal type to PEmpty.
theorem noMapFromSharpInitial :
    ¬ Nonempty ((sharp (Arrow (Type u)) (Type u)).obj emptyArrow ⟶ emptyArrow) := by
  rintro ⟨f⟩
  exact PEmpty.elim (f.right ((terminal.from PUnit.{u + 1}) PUnit.unit))

-- A left adjoint would transpose the initial object's map to its right-adjoint image
-- into the forbidden arrow above.
theorem sharpIsNotLeftAdjoint :
    ¬ (sharp (Arrow (Type u)) (Type u)).toFunctor.IsLeftAdjoint := by
  intro h
  obtain ⟨R, ⟨a⟩⟩ := h.exists_rightAdjoint
  exact noMapFromSharpInitial
    ⟨(a.homEquiv emptyArrow emptyArrow).symm (emptyArrowIsInitial.to (R.obj emptyArrow))⟩

end SharpBoundary

end CategoryTheory.Cohesive.BasicTests
