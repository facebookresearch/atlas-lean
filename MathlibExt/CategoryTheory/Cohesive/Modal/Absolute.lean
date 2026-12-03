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
# Cohesive modal absorption

Adapted from `SyntheticGeometry/Cohesive/Modal/Absolute.lean`.

The monads `shape = π₀ ⋙ disc` and `sharp = Γ ⋙ codisc`, and the comonad
`flat = Γ ⋙ disc`, are idempotent. Their multiplication and comultiplication
maps come from the counits and unit of the specified adjunctions.

The two triples of the cohesive quadruple give `flat ⋙ shape ≅ flat`,
`shape ⋙ flat ≅ shape`, `flat ⋙ sharp ≅ sharp`, and `sharp ⋙ flat ≅ flat`.
The inverse component of `flat ⋙ shape ≅ flat` is `shape.η.app (flat.obj X)`;
the forward component of `shape ⋙ flat ≅ shape` is `flat.ε.app (shape.obj X)`.
For `flat ⋙ sharp ≅ sharp`, the forward component is `sharp.map (flat.ε.app X)`;
for `sharp ⋙ flat ≅ flat`, the inverse component is `flat.map (sharp.η.app X)`.
At each `X`, the shape unit is invertible exactly when the flat counit is.
The endofunctor underlying sharp preserves finite limits because both `Γ` and `codisc`
are right adjoints.

For the adjoint pattern underlying cohesion, see F. W. Lawvere, *Axiomatic cohesion*,
Theory and Applications of Categories 19 (2007), no. 3, 41–49, Definition 2,
<https://tac.mta.ca/tac/volumes/19/3/19-03.pdf>. The shape/flat/sharp notation and
induced adjoint triple appear in U. Schreiber, *Differential cohomology in a cohesive
infinity-topos*,
Definition 3.4.4, <https://arxiv.org/abs/1310.7930v1>. These statements concern
ordinary natural isomorphisms under the displayed categorical hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Limits

namespace CategoryTheory.Cohesive

universe v u v' u'

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
  [CohesiveStructure C D]

/-- The shape multiplication is invertible; its component at `X` is
`disc.map (π₀DiscAdj.counit.app (π₀.obj X))`. -/
instance shapeMultiplicationIsIso : IsIso (shape C D).μ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.π₀ (C := C) (D := D))
      (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).counit)
    (CohesiveStructure.disc (C := C) (D := D)))
  infer_instance

/-- The flat comultiplication is invertible; its component at `X` is
`disc.map (discΓAdj.unit.app (Γ.obj X))`. -/
instance flatComultiplicationIsIso : IsIso (flat C D).δ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.Γ (C := C) (D := D))
      (CohesiveStructure.discΓAdj (C := C) (D := D)).unit)
    (CohesiveStructure.disc (C := C) (D := D)))
  infer_instance

/-- The sharp multiplication is invertible; its component at `X` is
`codisc.map (ΓCodiscAdj.counit.app (Γ.obj X))`. -/
instance sharpMultiplicationIsIso : IsIso (sharp C D).μ := by
  change IsIso (whiskerRight
    (whiskerLeft (CohesiveStructure.Γ (C := C) (D := D))
      (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).counit)
    (CohesiveStructure.codisc (C := C) (D := D)))
  infer_instance

/-- The isomorphism `flat ⋙ shape ≅ flat` has inverse component
`shape.η.app (flat.obj X)`. -/
def shapeFlatAbsorptionIso :
    (flat C D).toFunctor ⋙ (shape C D).toFunctor ≅ (flat C D).toFunctor :=
  Adjunction.Triple.coreflectionReflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple

/-- The inverse component of `shapeFlatAbsorptionIso C D` at `X` is
`(shape C D).η.app ((flat C D).obj X)`. -/
@[simp]
theorem shapeFlatAbsorptionIso_inv_app (X : C) :
    (shapeFlatAbsorptionIso C D).inv.app X =
      (shape C D).η.app ((flat C D).obj X) :=
  Adjunction.Triple.coreflectionReflectionIso_inv_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- The isomorphism `shape ⋙ flat ≅ shape` has forward component
`flat.ε.app (shape.obj X)`. -/
def flatShapeAbsorptionIso :
    (shape C D).toFunctor ⋙ (flat C D).toFunctor ≅ (shape C D).toFunctor :=
  Adjunction.Triple.reflectionCoreflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple

/-- The forward component of `flatShapeAbsorptionIso C D` at `X` is
`(flat C D).ε.app ((shape C D).obj X)`. -/
@[simp]
theorem flatShapeAbsorptionIso_hom_app (X : C) :
    (flatShapeAbsorptionIso C D).hom.app X =
      (flat C D).ε.app ((shape C D).obj X) :=
  Adjunction.Triple.reflectionCoreflectionIso_hom_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- The isomorphism `flat ⋙ sharp ≅ sharp` has forward component
`sharp.map (flat.ε.app X)`. -/
def sharpFlatAbsorptionIso :
    (flat C D).toFunctor ⋙ (sharp C D).toFunctor ≅ (sharp C D).toFunctor :=
  Adjunction.Triple.outerCoreflectionReflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple

/-- The forward component of `sharpFlatAbsorptionIso C D` at `X` is
`(sharp C D).map ((flat C D).ε.app X)`. -/
@[simp]
theorem sharpFlatAbsorptionIso_hom_app (X : C) :
    (sharpFlatAbsorptionIso C D).hom.app X =
      (sharp C D).map ((flat C D).ε.app X) :=
  Adjunction.Triple.outerCoreflectionReflectionIso_hom_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple X

/-- The isomorphism `sharp ⋙ flat ≅ flat` has inverse component
`flat.map (sharp.η.app X)`. -/
def flatSharpAbsorptionIso :
    (sharp C D).toFunctor ⋙ (flat C D).toFunctor ≅ (flat C D).toFunctor :=
  Adjunction.Triple.outerReflectionCoreflectionIso
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple

/-- The inverse component of `flatSharpAbsorptionIso C D` at `X` is
`(flat C D).map ((sharp C D).η.app X)`. -/
@[simp]
theorem flatSharpAbsorptionIso_inv_app (X : C) :
    (flatSharpAbsorptionIso C D).inv.app X =
      (flat C D).map ((sharp C D).η.app X) :=
  Adjunction.Triple.outerReflectionCoreflectionIso_inv_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).rightTriple X

/-- For each `X`, `(sharp C D).map ((flat C D).ε.app X)` is invertible. -/
instance sharpMapFlatCounitIsIso (X : C) :
    IsIso ((sharp C D).map ((flat C D).ε.app X)) := by
  rw [← sharpFlatAbsorptionIso_hom_app]
  infer_instance

/-- For each `X`, `(flat C D).map ((sharp C D).η.app X)` is invertible. -/
instance flatMapSharpUnitIsIso (X : C) :
    IsIso ((flat C D).map ((sharp C D).η.app X)) := by
  rw [← flatSharpAbsorptionIso_inv_app]
  infer_instance

/-- For each `X`, the shape unit is invertible exactly when the flat counit is invertible:
`IsIso ((shape C D).η.app X) ↔ IsIso ((flat C D).ε.app X)`. -/
theorem shapeFixed_iff_flatFixed (X : C) :
    IsIso ((shape C D).η.app X) ↔ IsIso ((flat C D).ε.app X) :=
  Adjunction.Triple.isIso_adj₁_unit_app_iff_isIso_adj₂_counit_app
    (CohesiveStructure.adjointQuadruple (C := C) (D := D)).leftTriple X

/-- The left-exact modality with functor `Γ ⋙ codisc` and unit `ΓCodiscAdj.unit`.
Its finite-limit preservation follows from the right adjoints `Γ` and `codisc`. -/
def sharpModality : LeftExactModality C := by
  letI : PreservesFiniteLimits (sharp C D).toFunctor := by
    change PreservesFiniteLimits
      (CohesiveStructure.Γ (C := C) (D := D) ⋙
        CohesiveStructure.codisc (C := C) (D := D))
    infer_instance
  exact LeftExactModality.ofIdempotentMonad (sharp C D)

end CategoryTheory.Cohesive
