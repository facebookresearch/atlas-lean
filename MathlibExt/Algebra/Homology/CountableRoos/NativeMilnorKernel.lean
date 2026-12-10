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

public import MathlibExt.Algebra.Homology.CountableRoos.FullFiniteQuotients

/-!
# The original native adjacent Milnor kernel of the unbounded model

The actual finite H¹ tower of the full total is zero. Its native Milnor
kernel inclusion is therefore invertible. The first tail's native Milnor
object is identified with the kernel of the actual completion map through
the earned H¹ tower comparison. The actual adjacent map retains the
literal identity-induced tail map; the coefficient automorphism explicitly
transports it to generic drop. Kernel isomorphisms follow from these actual
commuting squares. No CE or weak-convergence refutation is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

attribute [local instance] moduleCountableExactProducts

variable {k : Type u} [CommRing k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

theorem nativeFullFiniteHomologyOne_isZero (ρ : V →ₗ[k] V) (n : ℕ) :
    IsZero (((K ρ).dualResolutionFiniteQuotientCohomologyTower 0 1).obj (Opposite.op n)) := by
  change IsZero (((K ρ).dualResolutionFiniteTailQuotient 0 (1 + (n : ℤ)) (by omega)).homology 1)
  simpa only [fullFiniteQuotient, Nat.cast_add, Nat.cast_one, add_comm] using
    fullFinite_homologyOne_isZero ρ n

theorem nativeFullFiniteHomologyLimit_isZero (ρ : V →ₗ[k] V) :
    IsZero (limit ((K ρ).dualResolutionFiniteQuotientCohomologyTower 0 1)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply limit.hom_ext
  intro j
  cases j with
  | op n => exact (nativeFullFiniteHomologyOne_isZero ρ n).eq_of_tgt _ _

def tailZeroTotalIso (ρ : V →ₗ[k] V) : (K ρ).dualResolutionTail 0 ≅ total ρ := by
  letI : IsIso ((K ρ).dualResolutionTailInclusion 0) :=
    (K ρ).dualResolutionTailInclusion_isIso_of_inner_bound 0
      (fun i j hj => model_isZero_of_inner_negative (coefficient (k := k) (V := V)) 0
        (ModuleCat.ofHom ρ) none i j hj) 0 le_rfl
  exact asIso ((K ρ).dualResolutionTailInclusion 0)

def nativeMilnorZeroIso (ρ : V →ₗ[k] V) :
    ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 0 1).X₁ ≅
      ModuleCat.of k (Cokernel ρ) := by
  let S := (K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 0 1
  have hS := (K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex_shortExact 0 1
  have hzero : IsZero S.X₃ := nativeFullFiniteHomologyLimit_isZero ρ
  letI : IsIso S.f := hS.isIso_f_iff.mpr hzero
  exact asIso S.f ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℤ) 1).mapIso (tailZeroTotalIso ρ) ≪≫
      originalHomologyOneIso ρ

@[reassoc]
theorem nativeMilnorZeroIso_inclusion (ρ : V →ₗ[k] V) :
    (nativeMilnorZeroIso ρ).hom =
      ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 0 1).f ≫
        HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 0) 1 ≫
          (originalHomologyOneIso ρ).hom := rfl

def nativeMilnorOneIso (ρ : V →ₗ[k] V) :
    ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).X₁ ≅
      (completionShortComplex ρ).X₁ :=
  (K ρ).dualResolutionFiniteQuotientMilnorObstructionKernelIso 1 1 ≪≫
    kernel.mapIso ((K ρ).dualResolutionFiniteQuotientCohomologyLimitComparison 1 1)
      (completion ρ) (firstTailHomologyOneIso ρ)
      (lim.mapIso (actualFiniteHomologyTowerIso ρ)) (nativeMilnorComparison_matching ρ) ≪≫
        ModuleCat.kernelIsoKer (completion ρ)

/-- The first-tail object chart preserves the actual Milnor kernel
inclusion into the original first-tail H¹ object. -/
@[reassoc]
theorem nativeMilnorOneIso_inclusion (ρ : V →ₗ[k] V) :
    (nativeMilnorOneIso ρ).hom ≫ (completionShortComplex ρ).f =
      ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).f ≫
        (firstTailHomologyOneIso ρ).hom := by
  simp only [nativeMilnorOneIso, Iso.trans_hom, Category.assoc, completionShortComplex,
    ShortComplex.moduleCatMk, ShortComplex.mk_f,
    ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.mapIso, kernel.map, kernel.lift_ι,
    HomologicalComplex₂.dualResolutionFiniteQuotientMilnorObstructionKernelIso_ι_assoc]

/-- The original native adjacent map is identity-induced in the original
degree-one charts; its actual Milnor inclusions are retained. -/
@[reassoc]
theorem nativeMilnorMap_identityCoordinates (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientMilnorLimitObstructionMap 0 1 ≫
        (nativeMilnorZeroIso ρ).hom =
      (nativeMilnorOneIso ρ).hom ≫ identityAdjacentCompletion ρ := by
  have hcomp :
      HomologicalComplex.homologyMap ((K ρ).dualResolutionTailMap 0 1 (by omega)) 1 ≫
        HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 0) 1 =
      HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 1) 1 := by
    rw [← HomologicalComplex.homologyMap_comp,
      HomologicalComplex₂.dualResolutionTailMap_inclusion]
  calc
    _ = ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).f ≫
        HomologicalComplex.homologyMap ((K ρ).dualResolutionTailMap 0 1 (by omega)) 1 ≫
          HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 0) 1 ≫
            (originalHomologyOneIso ρ).hom := by
      rw [nativeMilnorZeroIso_inclusion]
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 0) 1 ≫
          (originalHomologyOneIso ρ).hom)
        ((K ρ).dualResolutionFiniteQuotientMilnorLimitObstructionMap_inclusion 0 1)
    _ = ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).f ≫
        HomologicalComplex.homologyMap ((K ρ).dualResolutionTailInclusion 1) 1 ≫
          (originalHomologyOneIso ρ).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).f ≫
          f ≫ (originalHomologyOneIso ρ).hom) hcomp
    _ = ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 1 1).f ≫
        (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (identityTailCokernel ρ) := by
      rw [firstTailHomologyOneIso_naturality]
    _ = _ := by
      simpa only [Category.assoc, identityAdjacentCompletion] using congrArg
        (fun f => f ≫ ModuleCat.ofHom (identityTailCokernel ρ)) (nativeMilnorOneIso_inclusion ρ).symm

def nativeMilnorZeroAdjustedIso (ρ : V →ₗ[k] V) :
    ((K ρ).dualResolutionFiniteQuotientMilnorLimitShortComplex 0 1).X₁ ≅
      ModuleCat.of k (Cokernel ρ) :=
  nativeMilnorZeroIso ρ ≪≫ (coefficientCokernelIso ρ).symm

/-- Explicit coefficient-automorphism transport gives the actual
commuting square whose kernels are compared below. -/
@[reassoc]
theorem nativeMilnorMap_dropTransport (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientMilnorLimitObstructionMap 0 1 ≫
        (nativeMilnorZeroAdjustedIso ρ).hom =
      (nativeMilnorOneIso ρ).hom ≫ adjacentCompletion ρ := by
  simp only [nativeMilnorZeroAdjustedIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [nativeMilnorMap_identityCoordinates_assoc]
  rw [← identityAdjacentCompletion_eq_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

def nativeLimitAdjacentKernelIso (ρ : V →ₗ[k] V) :
    kernel ((K ρ).dualResolutionFiniteQuotientMilnorLimitObstructionMap 0 1) ≅ AdjacentKernel ρ :=
  kernel.mapIso _ _ (nativeMilnorOneIso ρ) (nativeMilnorZeroAdjustedIso ρ)
    (nativeMilnorMap_dropTransport ρ)

/-- The original physical native Milnor kernel is identified only after
both native object charts and the actual adjacent-map transport are proved. -/
def nativeAdjacentMilnorKernelIso (ρ : V →ₗ[k] V) :
    (K ρ).dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel 0 0 ≅ AdjacentKernel ρ :=
  ((K ρ).dualResolutionFiniteQuotientMilnorLimitObstructionKernelIso 0 1).symm ≪≫
    nativeLimitAdjacentKernelIso ρ

end ModuleCat.CountableRoos.Realization

namespace ModuleCat.CountableRoos.Realization.Binary

attribute [local instance] ModuleCat.CountableRoos.Realization.moduleCountableExactProducts

/-- The actual unbounded integer model has a nonzero original native
adjacent Milnor kernel. This is a canonical obstruction, not a claim about
every possible weak filtration or about an original CE resolution. -/
theorem native_adjacent_milnor_kernel_not_isZero :
    ¬ IsZero ((K ModuleCat.CountableRoos.BinaryRoot.step).
      dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel 0 0) := by
  intro h
  exact ModuleCat.CountableRoos.BinaryRoot.adjacentKernel_not_isZero
    (h.of_iso (nativeAdjacentMilnorKernelIso ModuleCat.CountableRoos.BinaryRoot.step).symm)

end ModuleCat.CountableRoos.Realization.Binary
