/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundarySnakeNaturality
public import MathlibExtTest.Algebra.Homology.SpectralSequence.BoundarySnakeScalarTests

/-!
# Scalar squares of the boundary snake connecting map

Multiplication by an integer gives a square of the scalar-two boundary
sequence of the integer/ℤ/8 cancellation example. The induced kernel map
acts on its nonzero quotient-kernel class of four. Scalar three preserves
its nonzero readout; scalar two annihilates it. The connecting square
carries this same class through the kernel and boundary-cokernel maps.
Its value is zero because the initial incoming differential makes the
boundary object vanish, as proved for the original sequence.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.BoundarySnakeNaturality

open CategoryTheory Limits CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger
open MathlibExtTest.PositiveStageCoefficient
open MathlibExtTest.BoundarySnakeScalar

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "s1" => initialPageStage S (0, 0) 1
local notation "q" c => positiveStageKernelQuotientMap (scalarHom c) (0, 0) 0
local notation "b" c => positiveStageBoundaryKernelMap (scalarHom c) (0, 0) 0
local notation "δ2" => positiveBoundaryConnecting (scalarHom 2) (0, 0) 0

def scalarRow (c : ℤ) : positiveBoundaryQuotientSequence S (0, 0) 0 ⟶
    positiveBoundaryQuotientSequence S (0, 0) 0 :=
  positiveBoundaryQuotientSequenceMap (scalarHom c) (0, 0) 0

theorem scalarRow_comp (c d : ℤ) : scalarRow c ≫ scalarRow d = scalarRow (c * d) := by
  apply ShortComplex.Hom.ext
  · exact original_boundary_isZero.eq_of_src _ _
  · change (initialPageStageMap (scalarHom c) (0, 0) 1).hom ≫
      (initialPageStageMap (scalarHom d) (0, 0) 1).hom =
        (initialPageStageMap (scalarHom (c * d)) (0, 0) 1).hom
    rw [← initialPageStageMap_comp, scalarHom_comp]
  · change q c ≫ q d = q (c * d)
    rw [← positiveStageKernelQuotientMap_comp, scalarHom_comp]

theorem scalarRow_commute (c d : ℤ) : scalarRow c ≫ scalarRow d =
    scalarRow d ≫ scalarRow c := by
  rw [scalarRow_comp, scalarRow_comp, mul_comm c d]

/-- The kernel map is induced by the commuting scalar square on the same quotient. -/
def kernelScalarMap (d : ℤ) : kernel (q 2) ⟶ kernel (q 2) :=
  kernel.map (q 2) (q 2) (q d) (q d)
    (by simpa only [ShortComplex.comp_τ₃, scalarRow,
      positiveBoundaryQuotientSequenceMap] using
      congrArg ShortComplex.Hom.τ₃ (scalarRow_commute 2 d))

/-- The boundary cokernel map comes from the first components of that same square. -/
def cokernelScalarMap (d : ℤ) : cokernel (b 2) ⟶ cokernel (b 2) :=
  cokernel.map (b 2) (b 2) (b d) (b d)
    (by simpa only [ShortComplex.comp_τ₁, scalarRow,
      positiveBoundaryQuotientSequenceMap] using
      congrArg ShortComplex.Hom.τ₁ (scalarRow_commute 2 d))

@[reassoc]
theorem kernelScalarMap_ι (d : ℤ) : kernelScalarMap d ≫ kernel.ι (q 2) =
    kernel.ι (q 2) ≫ q d := by
  simp only [kernelScalarMap, kernel.map, kernel.lift_ι]

theorem kernelScalarMap_inclusion (d : ℤ) (x : kernel (q 2)) :
    kernel.ι (q 2) (kernelScalarMap d x) = q d (kernel.ι (q 2) x) := by
  simpa only [ModuleCat.comp_apply] using congrArg (fun f => f x) (kernelScalarMap_ι d)

theorem kernelScalarMap_read (d : ℤ) :
    readFinite (kernel.ι (q 2) (kernelScalarMap d kernelValue)) = ((d * 4 : ℤ) : ZMod 8) := by
  rw [kernelScalarMap_inclusion, kernelValue_inclusion]
  exact mapped_class_read d 4

/-- The induced maps commute with the connecting map through its canonical defect charts. -/
theorem connecting_scalar_square (d : ℤ) :
    δ2 ≫ cokernelScalarMap d = kernelScalarMap d ≫ δ2 :=
  ShortComplex.canonicalSnakeConnecting_naturality (scalarRow 2) (scalarRow 2)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (scalarRow d) (scalarRow d) (scalarRow_commute 2 d)

theorem connecting_scalar_value (d : ℤ) :
    δ2 (kernelScalarMap d kernelValue) = cokernelScalarMap d (δ2 kernelValue) := by
  simpa only [ModuleCat.comp_apply] using
    (congrArg (fun f => f kernelValue) (connecting_scalar_square d)).symm

theorem connecting_scalar_value_zero (d : ℤ) : δ2 (kernelScalarMap d kernelValue) = 0 := by
  rw [connecting_scalar_value, connecting_original_value_zero]
  exact (cokernelScalarMap d).hom.map_zero

theorem kernelScalarMap_one : kernelScalarMap 1 = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (q 2))).1
  simp only [kernelScalarMap_ι, scalarHom_one, positiveStageKernelQuotientMap_id,
    Category.comp_id, Category.id_comp]

theorem kernelScalarMap_comp (c d : ℤ) :
    kernelScalarMap c ≫ kernelScalarMap d = kernelScalarMap (c * d) := by
  apply (cancel_mono (kernel.ι (q 2))).1
  simp only [Category.assoc, kernelScalarMap_ι, kernelScalarMap_ι_assoc]
  rw [← positiveStageKernelQuotientMap_comp, scalarHom_comp]

theorem kernelScalarMap_two_value_zero : kernelScalarMap 2 kernelValue = 0 := by
  apply (ModuleCat.mono_iff_injective (kernel.ι (q 2))).mp inferInstance
  rw [kernelScalarMap_inclusion, kernelValue_inclusion, scalar_two_class_four_zero,
    (kernel.ι (q 2)).hom.map_zero]

theorem kernelScalarMap_two_not_mono : ¬ Mono (kernelScalarMap 2) := by
  intro h
  apply kernelValue_ne_zero
  apply (ModuleCat.mono_iff_injective (kernelScalarMap 2)).mp h
  rw [kernelScalarMap_two_value_zero, (kernelScalarMap 2).hom.map_zero]

theorem kernelScalarMap_three_ne_zero : kernelScalarMap 3 kernelValue ≠ 0 := by
  intro h
  have hread := kernelScalarMap_read 3
  rw [h, (kernel.ι (q 2)).hom.map_zero] at hread
  norm_num [readFinite, read3] at hread

example : kernelScalarMap 2 kernelValue = 0 := kernelScalarMap_two_value_zero
example : ¬ Mono (kernelScalarMap 2) := kernelScalarMap_two_not_mono
example : kernelScalarMap 3 kernelValue ≠ 0 := kernelScalarMap_three_ne_zero
example : δ2 (kernelScalarMap 3 kernelValue) = 0 := connecting_scalar_value_zero 3
example : kernelScalarMap 3 ≫ kernelScalarMap 5 = kernelScalarMap 15 := by
  simpa using kernelScalarMap_comp 3 5

end MathlibExtTest.BoundarySnakeNaturality
