/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleExactFunctorHomology
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosExactFunctorConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Exact target transport of the adjacent quotient and positive Roos reader

Finite exactness maps the original adjacent quotient and the kernel of its
natural projection to the corresponding native towers of the mapped cochain
diagram. Their projection square preserves the original homology reader.

The existing raw exact-functor connecting comparison then gives the positive
Roos square. Native limit and product-cokernel comparison maps are used as
maps. Preservation of the specific sequential limit or kernel-tower product
is imposed only when asserting that its corresponding comparison is an
isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe uC vC uD vD

namespace CochainComplex.DecreasingDiagram.ExactTarget

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- Native postcomposition maps the original tower objects pointwise. -/
abbrev postFunctor : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ D) :=
  (Functor.whiskeringRight ℕᵒᵖ C D).obj H

/-- The finite cokernel comparison uses the actual original adjacent tower square. -/
def quotientTowerMap (p n : ℤ) :
    cokernel (towerAdjacentMap F p n) ⋙ H ⟶
      cokernel (towerAdjacentMap (mappedDiagram H F) p n) :=
  (PreservesCokernel.iso (postFunctor H) (towerAdjacentMap F p n)).hom ≫
    cokernel.map ((postFunctor H).map (towerAdjacentMap F p n))
      (towerAdjacentMap (mappedDiagram H F) p n)
      (towerMap H F (p + 1) n) (successorTowerMap H F p n) (towerMap_adjacent H F p n)

instance quotientTowerMap_isIso (p n : ℤ) : IsIso (quotientTowerMap H F p n) := by
  dsimp only [quotientTowerMap]
  infer_instance

/-- The native quotient comparison preserves the same original cokernel projection. -/
@[reassoc]
theorem quotientTowerMap_π (p n : ℤ) :
    (postFunctor H).map (cokernel.π (towerAdjacentMap F p n)) ≫ quotientTowerMap H F p n =
      successorTowerMap H F p n ≫ cokernel.π (towerAdjacentMap (mappedDiagram H F) p n) := by
  simp only [quotientTowerMap, Category.assoc, PreservesCokernel.π_iso_hom_assoc,
    cokernel.map, cokernel.π_desc]

/-- The native kernel comparison follows the actual original quotient-projection square. -/
def kernelTowerMap (p n : ℤ) :
    kernel (cokernel.π (towerAdjacentMap F p n)) ⋙ H ⟶
      kernel (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) :=
  kernelComparison (cokernel.π (towerAdjacentMap F p n)) (postFunctor H) ≫
    kernel.map ((postFunctor H).map (cokernel.π (towerAdjacentMap F p n)))
      (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n))
      (successorTowerMap H F p n) (quotientTowerMap H F p n) (quotientTowerMap_π H F p n)

instance kernelTowerMap_isIso (p n : ℤ) : IsIso (kernelTowerMap H F p n) := by
  dsimp only [kernelTowerMap]
  infer_instance

/-- The original kernel inclusion is retained before any infinite-product comparison. -/
@[reassoc]
theorem kernelTowerMap_ι (p n : ℤ) :
    kernelTowerMap H F p n ≫ kernel.ι (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) =
      (postFunctor H).map (kernel.ι (cokernel.π (towerAdjacentMap F p n))) ≫
        successorTowerMap H F p n := by
  simp only [kernelTowerMap, Category.assoc, kernel.map, kernel.lift_ι,
    kernelComparison_comp_ι_assoc]

/-- The same native kernel sequence receives the finite exact-target comparisons. -/
def kernelSequenceMap (p n : ℤ) :
    (ShortComplex.kernelSequence (cokernel.π (towerAdjacentMap F p n))).map (postFunctor H) ⟶
      ShortComplex.kernelSequence (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) where
  τ₁ := kernelTowerMap H F p n
  τ₂ := successorTowerMap H F p n
  τ₃ := quotientTowerMap H F p n
  comm₁₂ := kernelTowerMap_ι H F p n
  comm₂₃ := (quotientTowerMap_π H F p n).symm

/-- The original adjacent homology reader commutes with exact target transport. -/
@[reassoc]
theorem homologyReader_comparison (p n : ℤ) :
    (postFunctor H).map (AdjacentQuotient.homologyReader F p n) ≫
        (Functor.const ℕᵒᵖ).map (adjacentHomologyMap H F p n) =
      quotientTowerMap H F p n ≫ AdjacentQuotient.homologyReader (mappedDiagram H F) p n := by
  apply (cancel_epi ((postFunctor H).map (cokernel.π (towerAdjacentMap F p n)))).1
  calc
    _ = (postFunctor H).map
        (cokernel.π (towerAdjacentMap F p n) ≫ AdjacentQuotient.homologyReader F p n) ≫
        (Functor.const ℕᵒᵖ).map (adjacentHomologyMap H F p n) := by
      rw [← Category.assoc, ← Functor.map_comp]
    _ = (postFunctor H).map (AdjacentQuotient.homologyTowerMap F p n) ≫
        (Functor.const ℕᵒᵖ).map (adjacentHomologyMap H F p n) := by
      rw [AdjacentQuotient.π_homologyReader]
    _ = successorTowerMap H F p n ≫ AdjacentQuotient.homologyTowerMap (mappedDiagram H F) p n :=
      homologyTowerMap_comparison H F p n
    _ = successorTowerMap H F p n ≫
        (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n) ≫
          AdjacentQuotient.homologyReader (mappedDiagram H F) p n) := by
      rw [AdjacentQuotient.π_homologyReader]
    _ = (successorTowerMap H F p n ≫
        cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) ≫
        AdjacentQuotient.homologyReader (mappedDiagram H F) p n :=
      (Category.assoc _ _ _).symm
    _ = ((postFunctor H).map (cokernel.π (towerAdjacentMap F p n)) ≫
        quotientTowerMap H F p n) ≫ AdjacentQuotient.homologyReader (mappedDiagram H F) p n := by
      rw [quotientTowerMap_π]
    _ = _ := Category.assoc _ _ _

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Finite quotient-tower transport preserves arbitrary original diagram coefficients. -/
@[reassoc]
theorem quotientTowerMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    (postFunctor H).map (AdjacentQuotient.quotientCoefficientMap τ p n) ≫
        quotientTowerMap H G p n =
      quotientTowerMap H F p n ≫
        AdjacentQuotient.quotientCoefficientMap (mappedCoefficient H τ) p n := by
  apply (cancel_epi ((postFunctor H).map (cokernel.π (towerAdjacentMap F p n)))).1
  simp only [← Functor.map_comp, Category.assoc,
    AdjacentQuotient.π_quotientCoefficientMap, quotientTowerMap_π,
    quotientTowerMap_π_assoc, Functor.map_comp,
    AdjacentQuotient.π_quotientCoefficientMap_assoc]
  rw [← Category.assoc, successorTowerMap_coefficient, Category.assoc]

/-- Finite kernel-tower transport preserves the same original quotient coefficients. -/
@[reassoc]
theorem kernelTowerMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    (postFunctor H).map (AdjacentQuotient.quotientProjectionKernelMap τ p n) ≫
        kernelTowerMap H G p n =
      kernelTowerMap H F p n ≫
        AdjacentQuotient.quotientProjectionKernelMap (mappedCoefficient H τ) p n := by
  apply (cancel_mono (kernel.ι (cokernel.π (towerAdjacentMap (mappedDiagram H G) p n)))).1
  simp only [Category.assoc, kernelTowerMap_ι, kernelTowerMap_ι_assoc,
    AdjacentQuotient.quotientProjectionKernelMap_ι,
    AdjacentQuotient.quotientProjectionKernelMap_ι_assoc, ← Functor.map_comp]
  rw [AdjacentQuotient.quotientProjectionKernelMap_ι, Functor.map_comp,
    ← Category.assoc, successorTowerMap_coefficient, Category.assoc]

section RawRoos

variable [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
    [HasLimitsOfShape ℕᵒᵖ D]
    (F)

omit [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D] in
/-- The original quotient-limit comparison uses the native limit map, without preservation. -/
def quotientLimitMap (p n : ℤ) :
    H.obj (limit (cokernel (towerAdjacentMap F p n))) ⟶
      limit (cokernel (towerAdjacentMap (mappedDiagram H F) p n)) :=
  limit.post (cokernel (towerAdjacentMap F p n)) H ≫ limMap (quotientTowerMap H F p n)

omit [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D] in
/-- The original kernel Roos comparison is the existing raw product-cokernel map. -/
def kernelRoosMap (p n : ℤ) :
    H.obj (sequentialLimOne (kernel (cokernel.π (towerAdjacentMap F p n)))) ⟶
      sequentialLimOne (kernel (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n))) :=
  SequentialRoos.cokernelComparison H (kernel (cokernel.π (towerAdjacentMap F p n))) ≫
    sequentialLimOneMap (kernelTowerMap H F p n)

omit [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D] in
/-- The actual kernel Roos map retains the original quotient projection and product comparison. -/
@[reassoc]
theorem kernelRoosMap_π (p n : ℤ) :
    H.map (sequentialLimOneπ (kernel (cokernel.π (towerAdjacentMap F p n)))) ≫
        kernelRoosMap H F p n =
      SequentialRoos.productComparison H (kernel (cokernel.π (towerAdjacentMap F p n))) ≫
        sequentialProductMap (kernelTowerMap H F p n) ≫
          sequentialLimOneπ (kernel (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n))) := by
  change H.map (sequentialLimOneπ (kernel (cokernel.π (towerAdjacentMap F p n)))) ≫
      (SequentialRoos.cokernelComparison H (kernel (cokernel.π (towerAdjacentMap F p n))) ≫
        sequentialLimOneMap (kernelTowerMap H F p n)) = _
  rw [← Category.assoc, SequentialRoos.cokernelComparison_π, Category.assoc,
    sequentialLimOneπ_comp_map]

/-- The positive native boundary commutes with exact target transport through actual maps. -/
@[reassoc]
theorem positiveObstruction_comparison (p n : ℤ) :
    H.map (sequentialEpiObstruction (cokernel.π (towerAdjacentMap F p n))) ≫
        kernelRoosMap H F p n =
      quotientLimitMap H F p n ≫
        sequentialEpiObstruction (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) := by
  let S := ShortComplex.kernelSequence (cokernel.π (towerAdjacentMap F p n))
  let T := ShortComplex.kernelSequence
    (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n))
  have hS : S.ShortExact := ShortComplex.kernelSequence_shortExact_of_epi _
  have hT : T.ShortExact := ShortComplex.kernelSequence_shortExact_of_epi _
  have hp : (S.map (postFunctor H)).ShortExact := sequentialPostSequence_shortExact H S hS
  change H.map (sequentialRoosConnecting S hS) ≫
      (SequentialRoos.cokernelComparison H S.X₁ ≫ sequentialLimOneMap (kernelTowerMap H F p n)) =
    (limit.post S.X₃ H ≫ limMap (quotientTowerMap H F p n)) ≫ sequentialRoosConnecting T hT
  calc
    _ = (H.map (sequentialRoosConnecting S hS) ≫ SequentialRoos.cokernelComparison H S.X₁) ≫
        sequentialLimOneMap (kernelTowerMap H F p n) := by rw [← Category.assoc]
    _ = (limit.post S.X₃ H ≫ sequentialRoosConnecting (S.map (postFunctor H)) hp) ≫
        sequentialLimOneMap (kernelTowerMap H F p n) := by
      rw [sequentialRoosConnecting_exactFunctor]
    _ = limit.post S.X₃ H ≫ (limMap (quotientTowerMap H F p n) ≫
        sequentialRoosConnecting T hT) := by
      rw [Category.assoc, sequentialRoosConnecting_naturality (kernelSequenceMap H F p n) hp hT]
    _ = _ := (Category.assoc _ _ _).symm

omit [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D] in
/-- Kernel Roos transport is an isomorphism only with the indicated actual product preservation. -/
instance kernelRoosMap_isIso (p n : ℤ)
    [PreservesLimit (Discrete.functor (fun r : ℕ =>
      (kernel (cokernel.π (towerAdjacentMap F p n))).obj (op r))) H] :
    IsIso (kernelRoosMap H F p n) := by
  haveI : IsIso (sequentialLimOneMap (kernelTowerMap H F p n)) := by
    change IsIso ((sequentialLimOneFunctor (C := D)).map (kernelTowerMap H F p n))
    infer_instance
  dsimp only [kernelRoosMap]
  infer_instance

omit [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D] in
/-- The quotient-limit comparison is an isomorphism with preservation of that actual limit. -/
instance quotientLimitMap_isIso (p n : ℤ)
    [PreservesLimit (cokernel (towerAdjacentMap F p n)) H] :
    IsIso (quotientLimitMap H F p n) := by
  haveI : IsIso (limMap (quotientTowerMap H F p n)) := by
    change IsIso (lim.map (quotientTowerMap H F p n))
    infer_instance
  dsimp only [quotientLimitMap]
  infer_instance

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

omit [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D] in
/-- The original kernel Roos comparison preserves arbitrary diagram coefficients. -/
@[reassoc]
theorem kernelRoosMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    H.map (sequentialLimOneMap (AdjacentQuotient.quotientProjectionKernelMap τ p n)) ≫
        kernelRoosMap H G p n =
      kernelRoosMap H F p n ≫ sequentialLimOneMap
        (AdjacentQuotient.quotientProjectionKernelMap (mappedCoefficient H τ) p n) := by
  simp only [kernelRoosMap, Category.assoc]
  rw [← Category.assoc, SequentialRoos.cokernelComparison_naturality, Category.assoc,
    ← sequentialLimOneMap_comp, kernelTowerMap_coefficient, sequentialLimOneMap_comp,
    ← Category.assoc]

end RawRoos

end CochainComplex.DecreasingDiagram.ExactTarget
