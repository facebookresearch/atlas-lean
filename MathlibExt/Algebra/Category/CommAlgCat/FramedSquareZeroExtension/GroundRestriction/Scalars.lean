/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Algebra.Tower

/-!
# Canonical ground-restriction scalar dictionaries

For R → k and a commutative k-algebra S, the restricted R-action is the
actual composite action. The coefficient module retains its S-action.
These scoped instances expose the original and composite scalar towers
needed by the native derivation restriction API. All ring and coefficient
carrier universes remain independent.
-/

@[expose] public section

universe uR uk u

namespace CommAlgCat.FramedGroundScalars

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k] [Algebra R k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}

/-- The actual restricted base-algebra action is the composite structural map. -/
scoped instance restrictedBaseAlgebra : Algebra R ↥S :=
  CommAlgCat.restrictedAlgebra (algebraMap R k) S

/-- The original coefficient action is the native ModuleCat restriction through S. -/
scoped instance originalCoefficientModule : Module k M.carrier :=
  Module.compHom M.carrier (algebraMap k ↥S)

/-- The restricted coefficient action is the actual composite structural action. -/
scoped instance restrictedCoefficientModule : Module R M.carrier :=
  Module.compHom M.carrier ((algebraMap k ↥S).comp (algebraMap R k))

/-- The original coefficient tower is the native ModuleCat algebra tower. -/
scoped instance originalCoefficientTower : IsScalarTower k ↥S M.carrier :=
  ModuleCat.Algebra.instIsScalarTowerCarrier (S₀ := k) (S := ↥S) (M := M)

/-- Ground and base structural maps form their actual composite tower. -/
scoped instance groundBaseTower : IsScalarTower R k ↥S :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Ground restriction retains the actual coefficient tower through k. -/
scoped instance groundCoefficientTower : IsScalarTower R k M.carrier :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The restricted ground/base/coefficient action is its actual composite tower. -/
scoped instance restrictedCoefficientTower : IsScalarTower R ↥S M.carrier :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

end CommAlgCat.FramedGroundScalars
