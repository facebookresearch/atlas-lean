/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.FirstTailCoordinates
public import MathlibExt.Algebra.Homology.CountableRoos.FiniteStages

/-!
# Actual differential cokernels, first-tail maps and finite prefix charts

The original chosen product total and its actual first tail have computed
countable difference matrices. Their native differential cokernels retain
the original coordinate projections. The actual tail inclusion induces the
identity map on target coordinates, hence the identity-induced tail
cokernel map. Its relation to generic drop is proved through the coefficient
automorphism.

Finite prefix maps of these actual coordinates retain the native finite
matrix cokernels and the original weighted quotient charts. Identifying
these maps with the native finite product-tail quotients is proved in
`FiniteQuotientCoordinates`; `FiniteCohomologyTower` retains their actual
H¹ maps and transitions under the resulting native homology charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

theorem originalDifferential_square (ρ : V →ₗ[k] V) :
    (total ρ).d 0 1 ≫ (degreeOneIso ρ).hom =
      (degreeZeroIso ρ).hom ≫ ModuleCat.ofHom (difference ρ) := by
  apply (cancel_epi (degreeZeroIso ρ).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using originalDifferential_eq_roos ρ

theorem firstTailDifferential_square (ρ : V →ₗ[k] V) :
    (firstTail ρ).d 0 1 ≫ (firstTailDegreeIso ρ (1 : Fin 2)).hom =
      (firstTailDegreeIso ρ (0 : Fin 2)).hom ≫ ModuleCat.ofHom (tailDifference ρ) := by
  apply (cancel_epi (firstTailDegreeIso ρ (0 : Fin 2)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using firstTailDifferential_eq_roosTail ρ

def originalToRoosCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((total ρ).d 0 1) ≅ cokernel (ModuleCat.ofHom (difference ρ)) :=
  cokernel.mapIso _ _ (degreeZeroIso ρ) (degreeOneIso ρ) (originalDifferential_square ρ)

def firstTailToRoosCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((firstTail ρ).d 0 1) ≅ cokernel (ModuleCat.ofHom (tailDifference ρ)) :=
  cokernel.mapIso _ _ (firstTailDegreeIso ρ (0 : Fin 2))
    (firstTailDegreeIso ρ (1 : Fin 2)) (firstTailDifferential_square ρ)

@[reassoc]
theorem originalToRoosCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π ((total ρ).d 0 1) ≫ (originalToRoosCokernelIso ρ).hom =
      (degreeOneIso ρ).hom ≫ cokernel.π (ModuleCat.ofHom (difference ρ)) := by
  simp only [originalToRoosCokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc]

@[reassoc]
theorem firstTailToRoosCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π ((firstTail ρ).d 0 1) ≫ (firstTailToRoosCokernelIso ρ).hom =
      (firstTailDegreeIso ρ (1 : Fin 2)).hom ≫
        cokernel.π (ModuleCat.ofHom (tailDifference ρ)) := by
  simp only [firstTailToRoosCokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc]

def originalCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((total ρ).d 0 1) ≅ ModuleCat.of k (Cokernel ρ) :=
  originalToRoosCokernelIso ρ ≪≫ differenceCokernelIso ρ

def firstTailCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((firstTail ρ).d 0 1) ≅ ModuleCat.of k (TailCokernel ρ) :=
  firstTailToRoosCokernelIso ρ ≪≫ tailDifferenceCokernelIso ρ

@[reassoc]
theorem originalCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π ((total ρ).d 0 1) ≫ (originalCokernelIso ρ).hom =
      (degreeOneIso ρ).hom ≫ ModuleCat.ofHom (difference ρ).range.mkQ := by
  rw [originalCokernelIso, Iso.trans_hom, ← Category.assoc,
    originalToRoosCokernelIso_projection, Category.assoc, differenceCokernelIso_projection]

@[reassoc]
theorem firstTailCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π ((firstTail ρ).d 0 1) ≫ (firstTailCokernelIso ρ).hom =
      (firstTailDegreeIso ρ (1 : Fin 2)).hom ≫ ModuleCat.ofHom (tailDifference ρ).range.mkQ := by
  rw [firstTailCokernelIso, Iso.trans_hom, ← Category.assoc,
    firstTailToRoosCokernelIso_projection, Category.assoc, tailDifferenceCokernelIso_projection]

/-- The actual first-tail inclusion induces this native cokernel map. -/
def actualFirstTailCokernelMap (ρ : V →ₗ[k] V) :
    cokernel ((firstTail ρ).d 0 1) ⟶ cokernel ((total ρ).d 0 1) :=
  cokernel.map _ _ (((K ρ).dualResolutionTailInclusion 1).f 0)
    (((K ρ).dualResolutionTailInclusion 1).f 1)
    (((K ρ).dualResolutionTailInclusion 1).comm 0 1).symm

/-- The actual map is identity-induced on target sequences, with both
native cokernel projections retained. -/
@[reassoc]
theorem actualFirstTailCokernelMap_coordinates (ρ : V →ₗ[k] V) :
    actualFirstTailCokernelMap ρ ≫ (originalCokernelIso ρ).hom =
      (firstTailCokernelIso ρ).hom ≫ ModuleCat.ofHom (identityTailCokernel ρ) := by
  apply (cancel_epi (cokernel.π ((firstTail ρ).d 0 1))).1
  simp only [actualFirstTailCokernelMap, cokernel.map, Category.assoc,
    cokernel.π_desc_assoc, originalCokernelIso_projection,
    firstTailCokernelIso_projection_assoc]
  rw [← Category.assoc, firstTailInclusion_targetCoordinates]
  simp only [Category.assoc]
  ext x
  exact (identityTailCokernel_mkQ ρ ((firstTailDegreeIso ρ (1 : Fin 2)).hom x)).symm

/-- Generic drop matches the actual map only after the earned coefficient
automorphism; literal equality with drop is not asserted. -/
@[reassoc]
theorem actualFirstTailCokernelMap_dropTransport (ρ : V →ₗ[k] V) :
    actualFirstTailCokernelMap ρ ≫ (originalCokernelIso ρ).hom =
      (firstTailCokernelIso ρ).hom ≫ ModuleCat.ofHom (tailToCokernel ρ) ≫
        (coefficientCokernelIso ρ).hom := by
  rw [actualFirstTailCokernelMap_coordinates]
  ext x
  exact congrArg (fun f => f ((firstTailCokernelIso ρ).hom x))
    (identityTailCokernel_eq_coefficient_drop ρ)

theorem firstTail_prefix_square (ρ : V →ₗ[k] V) (n : ℕ) :
    (firstTail ρ).d 0 1 ≫
        ((firstTailDegreeIso ρ (1 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n)) =
      ((firstTailDegreeIso ρ (0 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n)) ≫
        ModuleCat.ofHom (finiteDifference ρ n) := by
  have hp : ModuleCat.ofHom (tailDifference ρ) ≫ ModuleCat.ofHom (prefix n) =
      ModuleCat.ofHom (prefix n) ≫ ModuleCat.ofHom (finiteDifference ρ n) :=
    ModuleCat.hom_ext (finiteDifference_prefix ρ n).symm
  rw [← Category.assoc, firstTailDifferential_square, Category.assoc, hp, ← Category.assoc]

/-- The finite prefix map is induced by the actual chosen first-tail
degree coordinates and actual differential, rather than a supplied model. -/
def actualFirstTailFiniteCokernelProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel ((firstTail ρ).d 0 1) ⟶ cokernel (ModuleCat.ofHom (finiteDifference ρ n)) :=
  cokernel.map _ _
    ((firstTailDegreeIso ρ (0 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n))
    ((firstTailDegreeIso ρ (1 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n))
    (firstTail_prefix_square ρ n)

/-- The original finite-cokernel chart is matched by this actual product
tail prefix map; the weighted projection retains every real coordinate. -/
@[reassoc]
theorem actualFirstTailFiniteCokernelProjection_chart (ρ : V →ₗ[k] V) (n : ℕ) :
    actualFirstTailFiniteCokernelProjection ρ n ≫ (finiteCokernelIso ρ n).hom =
      (firstTailCokernelIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) := by
  apply (cancel_epi (cokernel.π ((firstTail ρ).d 0 1))).1
  simp only [actualFirstTailFiniteCokernelProjection, cokernel.map, Category.assoc,
    cokernel.π_desc_assoc, finiteCokernelIso_projection, firstTailCokernelIso_projection_assoc]
  ext x
  exact finiteQuotientProjection_prefix ρ n ((firstTailDegreeIso ρ (1 : Fin 2)).hom x)

end ModuleCat.CountableRoos.Realization
