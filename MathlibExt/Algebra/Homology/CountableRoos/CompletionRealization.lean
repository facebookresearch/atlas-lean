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

public import MathlibExt.Algebra.Homology.CountableRoos.FiniteQuotientCoordinates

/-!
# Actual product-tail differential-cokernel completion kernels

The completion map is computed from the original first-tail differential
cokernel and the actual finite product-tail quotient maps. Its kernel is
transported through the earned coordinate chart. The actual adjacent map
is the map induced by the original first-tail inclusion.

The coefficient automorphism explicitly corrects identity-induced target
coordinates versus generic drop. The resulting adjacent kernel is
isomorphic to the previously computed Roos completion kernel. This is a
differential-cokernel realization. The native cohomology-tower and Milnor
kernel comparisons use these coordinates in `FiniteCohomologyTower` and
`NativeMilnorKernel`, retaining the literal original tail maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

def actualDifferentialCompletion (ρ : V →ₗ[k] V) :
    cokernel ((firstTail ρ).d 0 1) ⟶ limit (finiteTower ρ) :=
  (firstTailCokernelIso ρ).hom ≫ completion ρ

/-- Every completion projection is the map induced by the original
native finite product-tail quotient, under its earned actual chart. -/
@[reassoc]
theorem actualDifferentialCompletion_π (ρ : V →ₗ[k] V) (n : ℕ) :
    actualDifferentialCompletion ρ ≫ limit.π (finiteTower ρ) (Opposite.op n) =
      actualFiniteDifferentialCokernelProjection ρ n ≫ (actualFiniteCokernelIso ρ n).hom := by
  rw [actualDifferentialCompletion, Category.assoc, completion_π,
    ← actualFiniteDifferentialCokernelProjection_chart]

def actualCompletionKernelIso (ρ : V →ₗ[k] V) :
    kernel (actualDifferentialCompletion ρ) ≅ (completionShortComplex ρ).X₁ :=
  kernel.mapIso (actualDifferentialCompletion ρ) (completion ρ)
    (firstTailCokernelIso ρ) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, actualDifferentialCompletion]) ≪≫
      ModuleCat.kernelIsoKer (completion ρ)

@[reassoc]
theorem actualCompletionKernelIso_inclusion (ρ : V →ₗ[k] V) :
    (actualCompletionKernelIso ρ).hom ≫ (completionShortComplex ρ).f =
      kernel.ι (actualDifferentialCompletion ρ) ≫ (firstTailCokernelIso ρ).hom := by
  simp only [actualCompletionKernelIso, Iso.trans_hom, Category.assoc,
    completionShortComplex, ShortComplex.moduleCatMk, ShortComplex.mk_f,
    ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.mapIso, kernel.map, kernel.lift_ι]

def actualAdjacentCompletion (ρ : V →ₗ[k] V) :
    kernel (actualDifferentialCompletion ρ) ⟶ cokernel ((total ρ).d 0 1) :=
  kernel.ι (actualDifferentialCompletion ρ) ≫ actualFirstTailCokernelMap ρ

def actualAdjacentTargetIso (ρ : V →ₗ[k] V) :
    cokernel ((total ρ).d 0 1) ≅ ModuleCat.of k (Cokernel ρ) :=
  originalCokernelIso ρ ≪≫ (coefficientCokernelIso ρ).symm

/-- The target correction is an earned automorphism; the actual adjacent
map is never replaced by drop without this explicit transport. -/
@[reassoc]
theorem actualAdjacentCompletion_transport (ρ : V →ₗ[k] V) :
    actualAdjacentCompletion ρ ≫ (actualAdjacentTargetIso ρ).hom =
      (actualCompletionKernelIso ρ).hom ≫ adjacentCompletion ρ := by
  simp only [actualAdjacentCompletion, actualAdjacentTargetIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  rw [actualFirstTailCokernelMap_dropTransport_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← actualCompletionKernelIso_inclusion_assoc]
  rfl

def actualAdjacentKernelIso (ρ : V →ₗ[k] V) :
    kernel (actualAdjacentCompletion ρ) ≅ AdjacentKernel ρ :=
  kernel.mapIso (actualAdjacentCompletion ρ) (adjacentCompletion ρ)
    (actualCompletionKernelIso ρ) (actualAdjacentTargetIso ρ)
    (actualAdjacentCompletion_transport ρ)

end ModuleCat.CountableRoos.Realization

namespace ModuleCat.CountableRoos.Realization.Binary

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev step := ModuleCat.CountableRoos.BinaryRoot.step

def bicomplex := K step

instance binary_bicomplex_hasTotal : bicomplex.HasTotal (.down ℤ) := by
  dsimp [bicomplex]
  infer_instance

def originalProductTotal := bicomplex.dualResolutionTotal

theorem original_degree_zero_homology_isZero : IsZero (originalProductTotal.homology 0) :=
  (ModuleCat.CountableRoos.BinaryRoot.native_inverseLimit_isZero).of_iso
    (originalHomologyZeroLimitIso step)

/-- The actual product-tail differential-cokernel completion kernel is
nonzero for the original shared-root coefficient map. No CE or infinity
comparison is asserted. -/
theorem actual_adjacent_completion_kernel_not_isZero :
    ¬ IsZero (kernel (actualAdjacentCompletion step)) := by
  intro h
  exact ModuleCat.CountableRoos.BinaryRoot.adjacentKernel_not_isZero
    (h.of_iso (actualAdjacentKernelIso step).symm)

end ModuleCat.CountableRoos.Realization.Binary
