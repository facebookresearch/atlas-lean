/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import MathlibExt.CategoryTheory.Cohesive.Basic
public import MathlibExt.CategoryTheory.Monad.LeftExactModality
public import MathlibExt.CategoryTheory.Adjunction.ModalAbsorption
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Absolute cohesive modal calculus

Adapted from `SyntheticGeometry/Cohesive/Modal/Absolute.lean`.

The actual cohesive adjoint string gives idempotent shape, flat and sharp
modalities. Its two overlapping triples give the four absorption isomorphisms
`shape(flat X) ≅ flat X`, `flat(shape X) ≅ shape X`,
`sharp(flat X) ≅ sharp X`, and `flat(sharp X) ≅ flat X`.

The comparisons retain their actual unit and counit maps. In particular,
`sharp` applied to the flat counit and `flat` applied to the sharp unit are
invertible. Shape-fixed and flat-fixed objects form the same discrete locus;
sharp is a separate codiscrete reflector.

This is the ordinary categorical fragment of the internal modal formulation of
cohesion. Its generic proofs need only adjunctions and full faithfulness; no
infinity-topos or higher mapping-space coherence is established here.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Limits

namespace CategoryTheory.Cohesive

universe v u v' u'

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
  [CohesiveStructure C D]

/-- Shape multiplication is invertible because the discrete embedding is fully
faithful. This is the multiplication of the chosen cohesive adjunction. -/
instance shapeMultiplicationIsIso : IsIso (shape C D).μ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.π₀ (C := C) (D := D))
      (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).counit)
    (CohesiveStructure.disc (C := C) (D := D)))
  infer_instance

/-- Flat comultiplication is invertible because the discrete embedding is
fully faithful. -/
instance flatComultiplicationIsIso : IsIso (flat C D).δ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.Γ (C := C) (D := D))
      (CohesiveStructure.discΓAdj (C := C) (D := D)).unit)
    (CohesiveStructure.disc (C := C) (D := D)))
  infer_instance

/-- Sharp multiplication is invertible because the codiscrete embedding is
fully faithful. -/
instance sharpMultiplicationIsIso : IsIso (sharp C D).μ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.Γ (C := C) (D := D))
      (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).counit)
    (CohesiveStructure.codisc (C := C) (D := D)))
  infer_instance

/-- The natural idempotence comparison for shape is its actual multiplication. -/
def shapeIdempotenceIso :
    (shape C D).toFunctor ⋙ (shape C D).toFunctor ≅ (shape C D).toFunctor :=
  asIso (shape C D).μ

/-- The natural idempotence comparison for flat is inverse comultiplication. -/
def flatIdempotenceIso :
    (flat C D).toFunctor ⋙ (flat C D).toFunctor ≅ (flat C D).toFunctor :=
  (asIso (flat C D).δ).symm

/-- The natural idempotence comparison for sharp is its actual multiplication. -/
def sharpIdempotenceIso :
    (sharp C D).toFunctor ⋙ (sharp C D).toFunctor ≅ (sharp C D).toFunctor :=
  asIso (sharp C D).μ

/-- Shape absorbs a flat source to that same flat object. -/
def shapeFlatAbsorptionIso :
    (flat C D).toFunctor ⋙ (shape C D).toFunctor ≅ (flat C D).toFunctor :=
  Adjunction.Triple.coreflectionReflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple

/-- The inverse shape/flat comparison is the shape unit on the flat object. -/
@[simp]
theorem shapeFlatAbsorptionIso_inv_app (X : C) :
    (shapeFlatAbsorptionIso C D).inv.app X =
      (shape C D).η.app ((flat C D).obj X) :=
  Adjunction.Triple.coreflectionReflectionIso_inv_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- Flat absorbs a shape source to that same shape object. -/
def flatShapeAbsorptionIso :
    (shape C D).toFunctor ⋙ (flat C D).toFunctor ≅ (shape C D).toFunctor :=
  Adjunction.Triple.reflectionCoreflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple

/-- The flat/shape comparison is the flat counit on the shape object. -/
@[simp]
theorem flatShapeAbsorptionIso_hom_app (X : C) :
    (flatShapeAbsorptionIso C D).hom.app X =
      (flat C D).ε.app ((shape C D).obj X) :=
  Adjunction.Triple.reflectionCoreflectionIso_hom_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- Sharp absorbs a flat source to the sharp reflection of the original object. -/
def sharpFlatAbsorptionIso :
    (flat C D).toFunctor ⋙ (sharp C D).toFunctor ≅ (sharp C D).toFunctor :=
  Adjunction.Triple.outerCoreflectionReflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple

/-- Sharp sends the actual flat counit to the sharp/flat absorption map. -/
@[simp]
theorem sharpFlatAbsorptionIso_hom_app (X : C) :
    (sharpFlatAbsorptionIso C D).hom.app X =
      (sharp C D).map ((flat C D).ε.app X) :=
  Adjunction.Triple.outerCoreflectionReflectionIso_hom_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple X

/-- Flat absorbs a sharp source to the flat coreflection of the original object. -/
def flatSharpAbsorptionIso :
    (sharp C D).toFunctor ⋙ (flat C D).toFunctor ≅ (flat C D).toFunctor :=
  Adjunction.Triple.outerReflectionCoreflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple

/-- Flat sends the actual sharp unit to the inverse flat/sharp absorption map. -/
@[simp]
theorem flatSharpAbsorptionIso_inv_app (X : C) :
    (flatSharpAbsorptionIso C D).inv.app X =
      (flat C D).map ((sharp C D).η.app X) :=
  Adjunction.Triple.outerReflectionCoreflectionIso_inv_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple X

/-- One canonical compatibility law in the internal formulation of cohesion:
sharp applied to the flat counit is invertible. -/
instance sharpMapFlatCounitIsIso (X : C) :
    IsIso ((sharp C D).map ((flat C D).ε.app X)) := by
  rw [← sharpFlatAbsorptionIso_hom_app]
  infer_instance

/-- The other canonical compatibility law: flat applied to the sharp unit is
invertible. -/
instance flatMapSharpUnitIsIso (X : C) :
    IsIso ((flat C D).map ((sharp C D).η.app X)) := by
  rw [← flatSharpAbsorptionIso_inv_app]
  infer_instance

/-- The shape reflection and flat coreflection fix the same discrete objects. -/
theorem shapeFixed_iff_flatFixed (X : C) :
    IsIso ((shape C D).η.app X) ↔ IsIso ((flat C D).ε.app X) :=
  Adjunction.Triple.unit_isIso_iff_counit_isIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- Sharp is a left-exact reflective modality. Its finite-limit preservation
comes from its actual right-adjoint factors, and its idempotence from full
faithfulness of the codiscrete embedding. -/
def sharpModality : LeftExactModality C := by
  letI : PreservesFiniteLimits (sharp C D).toFunctor := by
    change PreservesFiniteLimits
      (CohesiveStructure.Γ (C := C) (D := D) ⋙
        CohesiveStructure.codisc (C := C) (D := D))
    infer_instance
  exact LeftExactModality.ofIdempotentMonad (sharp C D)

end CategoryTheory.Cohesive
