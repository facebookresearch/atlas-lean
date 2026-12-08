/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowSelectedPreservation
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionHomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Actual scalar extension of the normalized arrow quotient

Native scalar extension is additive and monoidal in its original common
scalar/carrier universe. The finite-arrow split coordinates earn its two
selected preservation results. The normalized scalar map is the actual
comparison on `1 ⊗ x`, is semilinear for the original ring homomorphism,
and sends the original arrow coordinate to its actual image scalar.
No flatness of the scalar extension is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj Functor.LaxMonoidal
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u

namespace ModuleCat.ArrowCoalgebra

variable {R S : Type u} [CommRing R] [CommRing S]
local notation "E" => ModuleCat.extendScalars

local instance selectedScalarKernel (f : R →+* S) :
    PreservesLimit (parallelPair (SkewPrimitives.equation (leftPoint R) (rightPoint R)) 0) (E f) :=
  preserves_skewEquation R (E f)
local instance selectedScalarCokernel (f : R →+* S) :
    PreservesColimit (parallelPair (SkewPrimitives.difference (leftPoint R) (rightPoint R)) 0) (E f) :=
  preserves_difference R (E f)

/-- The actual target quotient in the original native scalar-extension image coalgebra. -/
abbrev extendedNormalized (f : R →+* S) : ModuleCat.{u} S :=
  SkewPrimitives.normalized
    (show 𝟙_ (ModuleCat.{u} S) ⟶ (LaxImage.coalgebra (E f) (carrier R)).X from
      Bimon.LocalImage.skewPoint (E f) (leftPoint R))
    (show 𝟙_ (ModuleCat.{u} S) ⟶ (LaxImage.coalgebra (E f) (carrier R)).X from
      Bimon.LocalImage.skewPoint (E f) (rightPoint R))

/-- The native normalized comparison and finite source coordinates earn this target isomorphism. -/
def scalarTargetIso (f : R →+* S) : extendedNormalized f ≅ 𝟙_ (ModuleCat.{u} S) :=
  targetNormalizedIso R (E f)

/-- The actual target arrow class comes from native unit comparison and source arrow descent. -/
def scalarTargetClass (f : R →+* S) : 𝟙_ (ModuleCat.{u} S) ⟶ extendedNormalized f :=
  targetArrowClass R (E f)

theorem scalarTargetIso_inv (f : R →+* S) :
    (scalarTargetIso f).inv = scalarTargetClass f := targetNormalizedIso_inv R (E f)

/-- This actual target arrow class has the prescribed target scalar coordinate. -/
@[simp]
theorem scalarTargetClass_coordinate (f : R →+* S) :
    scalarTargetClass f ≫ (scalarTargetIso f).hom = 𝟙 (𝟙_ (ModuleCat.{u} S)) := by
  rw [← scalarTargetIso_inv, Iso.inv_hom_id]

/-- The actual comparison on pure scalar-extension tensors is semilinear. -/
def scalarMap (f : R →+* S) : normalized R →ₛₗ[f] extendedNormalized f := by
  letI : Algebra R S := f.toAlgebra
  let β := LaxImage.normalizedComparison (E f) (carrier R) (leftPoint R) (rightPoint R)
  refine { toFun := fun x => β ((1 : S) ⊗ₜ[R] x), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    rw [TensorProduct.tmul_add, map_add]
  · intro r x
    calc
      β ((1 : S) ⊗ₜ[R] (r • x)) = β ((r • (1 : S)) ⊗ₜ[R] x) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      _ = β ((f r : S) ⊗ₜ[R] x) := by simp [Algebra.smul_def]
      _ = β (f r • ((1 : S) ⊗ₜ[R] x)) := by
        rw [← TensorProduct.smul_tmul']; simp
      _ = f r • β ((1 : S) ⊗ₜ[R] x) := map_smul β _ _

/-- The source ring scalar is represented by the actual native unit comparison. -/
private theorem scalar_unit (f : R →+* S) (r : R) :
    ε (E f) (f r) = (1 : S) ⊗ₜ[R,f] r := by
  letI : Algebra R S := f.toAlgebra
  calc
    ε (E f) (f r) = (f r : S) ⊗ₜ[R] (1 : R) := by rw [ModuleCat.extendScalars_ε]; rfl
    _ = (r • (1 : S)) ⊗ₜ[R] (1 : R) := by simp [Algebra.smul_def]
    _ = (1 : S) ⊗ₜ[R] (r • (1 : R)) := by
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    _ = (1 : S) ⊗ₜ[R] r := by simp

/-- The actual scalar map carries the original arrow class to the actual image scalar class. -/
@[simp]
theorem scalarMap_arrowClass (f : R →+* S) (r : R) :
    scalarMap f (arrowClass R r) = scalarTargetClass f (f r) := by
  change LaxImage.normalizedComparison (E f) (carrier R) (leftPoint R) (rightPoint R)
      ((1 : S) ⊗ₜ[R,f] (arrowClass R r)) =
    LaxImage.normalizedComparison (E f) (carrier R) (leftPoint R) (rightPoint R)
      ((E f).map (arrowClass R) (ε (E f) (f r)))
  rw [scalar_unit, ModuleCat.ExtendScalars.map_tmul]

/-- Every scalar-map value has the actual image of its original normalized coordinate. -/
theorem scalarMap_coordinate (f : R →+* S) (x : normalized R) :
    (scalarTargetIso f).hom (scalarMap f x) = f (normalizedCoordinate R x) := by
  have hx : arrowClass R (normalizedCoordinate R x) = x :=
    congrArg (fun k : normalized R ⟶ normalized R => k x) (normalizedCoordinate_arrowClass R)
  calc
    (scalarTargetIso f).hom (scalarMap f x) =
        (scalarTargetIso f).hom (scalarMap f (arrowClass R (normalizedCoordinate R x))) :=
      congrArg (fun y : normalized R => (scalarTargetIso f).hom (scalarMap f y)) hx.symm
    _ = (scalarTargetIso f).hom (scalarTargetClass f (f (normalizedCoordinate R x))) := by
      rw [scalarMap_arrowClass]
    _ = f (normalizedCoordinate R x) :=
      congrArg (fun k : 𝟙_ (ModuleCat.{u} S) ⟶ 𝟙_ (ModuleCat.{u} S) =>
        k (f (normalizedCoordinate R x))) (scalarTargetClass_coordinate f)

/-- Nonzero target scalars give nonzero actual target normalized classes. -/
theorem scalarTargetClass_ne_zero (f : R →+* S) {s : S} (hs : s ≠ 0) :
    scalarTargetClass f s ≠ 0 := by
  intro h
  have q := congrArg (fun x : extendedNormalized f => (scalarTargetIso f).hom x) h
  have hc := congrArg (fun k : 𝟙_ (ModuleCat.{u} S) ⟶ 𝟙_ (ModuleCat.{u} S) => k s)
    (scalarTargetClass_coordinate f)
  apply hs
  simpa only [map_zero] using hc.symm.trans q

end ModuleCat.ArrowCoalgebra
