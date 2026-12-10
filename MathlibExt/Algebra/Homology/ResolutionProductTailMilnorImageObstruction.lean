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

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration

/-!
# Adjacent-tail Milnor obstructions of infinite cycles

The kernel of the first-layer connecting map followed by the inverse-cohomology
comparison maps to the Milnor obstruction of the next tail. That obstruction
lands in the kernel of the map to the preceding tail's Milnor obstruction.
Monicity of this adjacent map therefore identifies these inverse cycles with
the actual first-layer cycles. The Milnor objects themselves may remain nonzero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)] [HasCountableProducts D] [CountableAB4Star D]

/-- The inverse-cycle obstruction in the original physical Milnor cokernel. -/
def dualResolutionTailInverseCycleRawMilnorObstruction (p n : ℤ) :
    kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) ⟶
      cokernel (HomologicalComplex.homologyMap
        (K.dualResolutionFiniteQuotientRoosDifference (p + 1)) n) :=
  K.dualResolutionTailFirstLayerInverseCycleObstruction p n ≫
    (K.dualResolutionFiniteQuotientCohomologyObstructionIso (p + 1) n).inv

/-- Inclusion of the obstruction is the original first-layer connecting map. -/
@[reassoc]
theorem dualResolutionTailInverseCycleRawMilnorObstruction_inclusion (p n : ℤ) :
    K.dualResolutionTailInverseCycleRawMilnorObstruction p n ≫
        (K.dualResolutionFiniteQuotientMilnorShortComplex (p + 1) (n + 1)).f =
      kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) ≫
        K.dualResolutionTailFirstLayerConnecting p n := by
  simpa only [dualResolutionTailInverseCycleRawMilnorObstruction,
    dualResolutionFiniteQuotientMilnorLimitShortComplex,
    dualResolutionFiniteQuotientCohomologyMilnorShortComplex,
    add_sub_cancel_right, Category.assoc] using
      K.dualResolutionTailFirstLayerInverseCycleObstruction_inclusion p n

/-- The actual inverse-cycle obstruction vanishes in the preceding tail's Milnor object. -/
theorem dualResolutionTailInverseCycleRawMilnorObstruction_adjacent (p n : ℤ) :
    K.dualResolutionTailInverseCycleRawMilnorObstruction p n ≫
      K.dualResolutionFiniteQuotientMilnorObstructionMap p n = 0 := by
  letI : Mono (K.dualResolutionFiniteQuotientMilnorShortComplex p (n + 1)).f :=
    (K.dualResolutionFiniteQuotientMilnorShortComplex_shortExact p (n + 1)).mono_f
  have hcomm : K.dualResolutionFiniteQuotientMilnorObstructionMap p n ≫
        (K.dualResolutionFiniteQuotientMilnorShortComplex p (n + 1)).f =
      (K.dualResolutionFiniteQuotientMilnorShortComplex (p + 1) (n + 1)).f ≫
        HomologicalComplex.homologyMap
          (K.dualResolutionTailMap p (p + 1) (by omega)) (n + 1) := by
    simpa only [dualResolutionFiniteQuotientMilnorAdjacentTailMap,
      add_sub_cancel_right] using
        (K.dualResolutionFiniteQuotientMilnorAdjacentTailMap p (n + 1)).comm₁₂
  have hδ : K.dualResolutionTailFirstLayerConnecting p n ≫
      HomologicalComplex.homologyMap
        (K.dualResolutionTailMap p (p + 1) (by omega)) (n + 1) = 0 :=
    (K.dualResolutionTailFirstLayerShortComplex_shortExact p).δ_comp n (n + 1) rfl
  apply (cancel_mono (K.dualResolutionFiniteQuotientMilnorShortComplex p (n + 1)).f).1
  rw [Category.assoc, hcomm, ← Category.assoc,
    dualResolutionTailInverseCycleRawMilnorObstruction_inclusion,
    Category.assoc, hδ, comp_zero, zero_comp]

/-- The actual obstruction factors through the adjacent-tail Milnor kernel. -/
def dualResolutionTailInverseCycleAdjacentMilnorKernel (p n : ℤ) :
    kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) ⟶
      K.dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel p n :=
  kernel.lift (K.dualResolutionFiniteQuotientMilnorObstructionMap p n)
    (K.dualResolutionTailInverseCycleRawMilnorObstruction p n)
    (K.dualResolutionTailInverseCycleRawMilnorObstruction_adjacent p n)

/-- The kernel factor retains the actual inverse-cycle obstruction. -/
@[reassoc]
theorem dualResolutionTailInverseCycleAdjacentMilnorKernel_ι (p n : ℤ) :
    K.dualResolutionTailInverseCycleAdjacentMilnorKernel p n ≫
        kernel.ι (K.dualResolutionFiniteQuotientMilnorObstructionMap p n) =
      K.dualResolutionTailInverseCycleRawMilnorObstruction p n :=
  kernel.lift_ι _ _ _

/-- Injectivity of the adjacent Milnor map makes every inverse cycle an actual cycle. -/
theorem dualResolutionTailInverseCycle_connecting_eq_zero_of_adjacent_mono (p n : ℤ)
    [Mono (K.dualResolutionFiniteQuotientMilnorObstructionMap p n)] :
    kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) ≫
      K.dualResolutionTailFirstLayerConnecting p n = 0 := by
  have h : K.dualResolutionTailInverseCycleRawMilnorObstruction p n = 0 := by
    apply (cancel_mono (K.dualResolutionFiniteQuotientMilnorObstructionMap p n)).1
    rw [dualResolutionTailInverseCycleRawMilnorObstruction_adjacent, zero_comp]
  rw [← dualResolutionTailInverseCycleRawMilnorObstruction_inclusion, h, zero_comp]

/-- Actual and inverse cycles agree when the adjacent Milnor map is injective. -/
def dualResolutionTailInverseCycleActualIsoOfAdjacentMilnorMono (p n : ℤ)
    [Mono (K.dualResolutionFiniteQuotientMilnorObstructionMap p n)] :
    kernel (K.dualResolutionTailFirstLayerInverseConnecting p n) ≅
      kernel (K.dualResolutionTailFirstLayerConnecting p n) where
  hom := kernel.lift (K.dualResolutionTailFirstLayerConnecting p n)
    (kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n))
    (K.dualResolutionTailInverseCycle_connecting_eq_zero_of_adjacent_mono p n)
  inv := kernel.lift (K.dualResolutionTailFirstLayerInverseConnecting p n)
    (kernel.ι (K.dualResolutionTailFirstLayerConnecting p n)) (by
      rw [dualResolutionTailFirstLayerInverseConnecting, ← Category.assoc,
        kernel.condition, zero_comp])
  hom_inv_id := by
    apply (cancel_mono (kernel.ι
      (K.dualResolutionTailFirstLayerInverseConnecting p n))).1
    simp only [Category.assoc, kernel.lift_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι
      (K.dualResolutionTailFirstLayerConnecting p n))).1
    simp only [Category.assoc, kernel.lift_ι, Category.id_comp]

end HomologicalComplex₂
