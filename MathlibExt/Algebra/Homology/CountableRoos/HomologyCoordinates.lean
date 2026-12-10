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

public import MathlibExt.Algebra.Homology.CountableRoos.CokernelCoordinates
public import MathlibExt.Algebra.Homology.CountableRoos.FiniteRootObstruction
public import MathlibExt.Algebra.Homology.HomologicalComplex.CokernelOfZeroOutgoing

/-!
# Homology of the original chosen product total and its first tail

The actual two-diagonal support supplies the omitted degree objects.
Native zero-incoming and zero-outgoing homology data then compute degree
zero as the original compatible-sequence kernel and degree one as the
original Roos cokernel. The actual first tail has the tail-difference
cokernel in degree one. No infinity-page or CE comparison is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

theorem tail_degree_isZero (ρ : V →ₗ[k] V) (p n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    IsZero (((K ρ).dualResolutionTail p).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ((K ρ).dualResolutionTailDegreeFanIsLimit p n).hom_ext
  intro j
  rcases j with ⟨m⟩
  have hX : IsZero ((K ρ).dualResolutionTailDegreeRowFamily p n m) :=
    (model_isZero_of_total_ne (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ)
      none (n - (p + (m : ℤ))) (p + (m : ℤ)) (by omega) (by omega)).unop
  exact hX.eq_of_tgt _ _

private theorem original_sc_one_g_zero (ρ : V →ₗ[k] V) : ((total ρ).sc 1).g = 0 := by
  have h₂ := total_degree_isZero ρ 2 (by omega) (by omega)
  change (total ρ).dFrom 1 = 0
  rw [(total ρ).dFrom_eq (show (.up ℤ).Rel 1 2 by change (1 : ℤ) + 1 = 2; omega),
    h₂.eq_of_tgt _ 0, zero_comp]

private theorem firstTail_sc_one_g_zero (ρ : V →ₗ[k] V) : ((firstTail ρ).sc 1).g = 0 := by
  have h₂ := tail_degree_isZero ρ 1 2 (by omega) (by omega)
  change (firstTail ρ).dFrom 1 = 0
  rw [(firstTail ρ).dFrom_eq (show (.up ℤ).Rel 1 2 by change (1 : ℤ) + 1 = 2; omega),
    h₂.eq_of_tgt _ 0, zero_comp]

private def originalOneCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((total ρ).dTo 1) ≅ cokernel ((total ρ).d 0 1) :=
  cokernel.mapIso _ _
    ((total ρ).xPrevIso (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega))
    (Iso.refl _) (by
      simpa only [Iso.refl_hom, Category.comp_id] using
        (total ρ).dTo_eq (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega))

private def firstTailOneCokernelIso (ρ : V →ₗ[k] V) :
    cokernel ((firstTail ρ).dTo 1) ≅ cokernel ((firstTail ρ).d 0 1) :=
  cokernel.mapIso _ _
    ((firstTail ρ).xPrevIso (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega))
    (Iso.refl _) (by
      simpa only [Iso.refl_hom, Category.comp_id] using
        (firstTail ρ).dTo_eq (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega))

/-- Degree-one homology of the original chosen product total is its
computed original countable-difference cokernel. -/
def originalHomologyOneIso (ρ : V →ₗ[k] V) :
    (total ρ).homology 1 ≅ ModuleCat.of k (Cokernel ρ) :=
  (total ρ).homologyIsoCokernelOfZeroOutgoing 0 1
    (by change (0 : ℤ) + 1 = 1; omega) (original_sc_one_g_zero ρ) ≪≫
      originalCokernelIso ρ

/-- Degree-one homology of the actual first product tail retains the
original first-coordinate tail-difference cokernel. -/
def firstTailHomologyOneIso (ρ : V →ₗ[k] V) :
    (firstTail ρ).homology 1 ≅ ModuleCat.of k (TailCokernel ρ) :=
  (firstTail ρ).homologyIsoCokernelOfZeroOutgoing 0 1
    (by change (0 : ℤ) + 1 = 1; omega) (firstTail_sc_one_g_zero ρ) ≪≫
      firstTailCokernelIso ρ

@[reassoc]
theorem originalHomologyOneIso_projection (ρ : V →ₗ[k] V) :
    (total ρ).homologyπ 1 ≫ (originalHomologyOneIso ρ).hom =
      (total ρ).iCycles 1 ≫ (degreeOneIso ρ).hom ≫
        ModuleCat.ofHom (difference ρ).range.mkQ := by
  rw [originalHomologyOneIso, Iso.trans_hom, ← Category.assoc,
    HomologicalComplex.homologyIsoCokernelOfZeroOutgoing_projection,
    Category.assoc, originalCokernelIso_projection]

@[reassoc]
theorem firstTailHomologyOneIso_projection (ρ : V →ₗ[k] V) :
    (firstTail ρ).homologyπ 1 ≫ (firstTailHomologyOneIso ρ).hom =
      (firstTail ρ).iCycles 1 ≫ (firstTailDegreeIso ρ (1 : Fin 2)).hom ≫
        ModuleCat.ofHom (tailDifference ρ).range.mkQ := by
  rw [firstTailHomologyOneIso, Iso.trans_hom, ← Category.assoc,
    HomologicalComplex.homologyIsoCokernelOfZeroOutgoing_projection,
    Category.assoc, firstTailCokernelIso_projection]

/-- The actual native H¹ tail-inclusion map is identity-induced on
target sequences. Generic drop is not substituted for this literal map. -/
@[reassoc]
theorem firstTailHomologyOneIso_naturality (ρ : V →ₗ[k] V) :
    HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 1) 1 ≫
        (originalHomologyOneIso ρ).hom =
      (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (identityTailCokernel ρ) := by
  simp only [originalHomologyOneIso, firstTailHomologyOneIso, Iso.trans_hom]
  rw [← Category.assoc, HomologicalComplex.homologyIsoCokernelOfZeroOutgoing_naturality,
    Category.assoc, actualFirstTailCokernelMap_coordinates]

@[reassoc]
theorem firstTailHomologyOneIso_dropTransport (ρ : V →ₗ[k] V) :
    HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 1) 1 ≫
        (originalHomologyOneIso ρ).hom =
      (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (tailToCokernel ρ) ≫
        (coefficientCokernelIso ρ).hom := by
  rw [firstTailHomologyOneIso_naturality]
  ext x
  exact congrArg (fun f => f ((firstTailHomologyOneIso ρ).hom x))
    (identityTailCokernel_eq_coefficient_drop ρ)

private theorem original_sc_zero_f_zero (ρ : V →ₗ[k] V) : ((total ρ).sc 0).f = 0 := by
  have h₋₁ := total_degree_isZero ρ (-1) (by omega) (by omega)
  change (total ρ).dTo 0 = 0
  rw [(total ρ).dTo_eq (show (.up ℤ).Rel (-1) 0 by change (-1 : ℤ) + 1 = 0; omega),
    h₋₁.eq_of_src _ 0, comp_zero]

private def originalZeroKernelIso (ρ : V →ₗ[k] V) :
    kernel ((total ρ).dFrom 0) ≅ kernel (ModuleCat.ofHom (difference ρ)) :=
  kernel.mapIso _ _ (degreeZeroIso ρ)
    (((total ρ).xNextIso
      (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega)) ≪≫ degreeOneIso ρ)
    (by
      rw [(total ρ).dFrom_eq
        (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega)]
      simpa only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] using
        originalDifferential_square ρ)

/-- Actual degree-zero homology is the actual compatible-sequence kernel. -/
def originalHomologyZeroIso (ρ : V →ₗ[k] V) :
    (total ρ).homology 0 ≅ ModuleCat.of k (difference ρ).ker :=
  (ShortComplex.LeftHomologyData.ofHasKernel ((total ρ).sc 0)
    (original_sc_zero_f_zero ρ)).homologyIso ≪≫ originalZeroKernelIso ρ ≪≫
      ModuleCat.kernelIsoKer (ModuleCat.ofHom (difference ρ))

def originalHomologyZeroLimitIso (ρ : V →ₗ[k] V) :
    (total ρ).homology 0 ≅ limit (ModuleCat.CountableRoos.tower ρ) :=
  originalHomologyZeroIso ρ ≪≫ (ModuleCat.CountableRoos.limitCyclesIso ρ).symm

end ModuleCat.CountableRoos.Realization
