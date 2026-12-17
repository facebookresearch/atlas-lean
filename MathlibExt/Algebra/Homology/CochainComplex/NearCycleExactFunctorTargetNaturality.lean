/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleExactFunctorRoos

/-!
# Naturality in the exact target functor

An arbitrary natural transformation between additive exact target functors
acts on the original decreasing cochain diagram by native prolongation.
The finite near-cycle, quotient-tower and kernel-tower comparisons preserve
that transformation. The existing raw Roos target comparison then preserves
the same original kernel-cokernel map, without product preservation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe uC vC uD vD

namespace CochainComplex.DecreasingDiagram.ExactTarget

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (H J : C ⥤ D) [H.Additive] [J.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    (β : H ⟶ J) (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- Native prolongation gives the actual target coefficient on the original diagram. -/
abbrev targetCoefficient : mappedDiagram H F ⟶ mappedDiagram J F :=
  Functor.whiskerLeft F (NatTrans.mapHomologicalComplex β (.up ℤ))

/-- The original near-cycle comparison is natural in arbitrary exact-target coefficients. -/
@[reassoc]
theorem nearCycleMap_target (p : ℤ) (r : ℕ) (n : ℤ) :
    β.app (nearCycles F p r n) ≫ nearCycleMap J F p r n =
      nearCycleMap H F p r n ≫ coefficientMap (targetCoefficient H J β F) p r n := by
  apply (cancel_mono (ι (mappedDiagram J F) p r n)).1
  simp only [Category.assoc, nearCycleMap_ι, nearCycleMap_ι_assoc,
    coefficientMap_ι, coefficientMap_ι_assoc]
  change β.app (nearCycles F p r n) ≫ J.map (ι F p r n) =
    H.map (ι F p r n) ≫ β.app ((F.obj (op p)).X n)
  exact (β.naturality (ι F p r n)).symm

/-- The actual cochain quotient comparison retains the same native target coefficient. -/
@[reassoc]
theorem quotientComplexIso_target (p : ℤ) (r : ℕ) :
    (NatTrans.mapHomologicalComplex β (.up ℤ)).app (QuotientModel.complex F p r) ≫
        (quotientComplexIso J F p r).hom =
      (quotientComplexIso H F p r).hom ≫
        AdjacentQuotient.quotientComplexMap (targetCoefficient H J β F) p r := by
  apply (cancel_epi ((H.mapHomologicalComplex (.up ℤ)).map
    (QuotientModel.projection F p r))).1
  calc
    _ = ((H.mapHomologicalComplex (.up ℤ)).map (QuotientModel.projection F p r) ≫
        (NatTrans.mapHomologicalComplex β (.up ℤ)).app (QuotientModel.complex F p r)) ≫
        (quotientComplexIso J F p r).hom := (Category.assoc _ _ _).symm
    _ = ((NatTrans.mapHomologicalComplex β (.up ℤ)).app (F.obj (op p)) ≫
        (J.mapHomologicalComplex (.up ℤ)).map (QuotientModel.projection F p r)) ≫
        (quotientComplexIso J F p r).hom := by rw [NatTrans.naturality]
    _ = (NatTrans.mapHomologicalComplex β (.up ℤ)).app (F.obj (op p)) ≫
        QuotientModel.projection (mappedDiagram J F) p r := by
      rw [Category.assoc, quotientComplexIso_π]
    _ = QuotientModel.projection (mappedDiagram H F) p r ≫
        AdjacentQuotient.quotientComplexMap (targetCoefficient H J β F) p r :=
      (AdjacentQuotient.projection_quotientComplexMap (targetCoefficient H J β F) p r).symm
    _ = ((H.mapHomologicalComplex (.up ℤ)).map (QuotientModel.projection F p r) ≫
        (quotientComplexIso H F p r).hom) ≫
        AdjacentQuotient.quotientComplexMap (targetCoefficient H J β F) p r := by
      rw [quotientComplexIso_π]
    _ = _ := Category.assoc _ _ _

/-- The positive-offset finite tower comparison preserves the target transformation. -/
@[reassoc]
theorem successorTowerMap_target (p n : ℤ) :
    Functor.whiskerLeft (sequentialSuccessorTower (tower F p n)) β ≫
        successorTowerMap J F p n =
      successorTowerMap H F p n ≫
        sequentialSuccessorMap (towerCoefficientMap (targetCoefficient H J β F) p n) := by
  apply NatTrans.ext
  funext r
  exact nearCycleMap_target H J β F p (r.unop + 1) n

private theorem post_target_naturality {T U : ℕᵒᵖ ⥤ C} (μ : T ⟶ U) :
    Functor.whiskerRight μ H ≫ Functor.whiskerLeft U β =
      Functor.whiskerLeft T β ≫ Functor.whiskerRight μ J := by
  apply NatTrans.ext
  funext r
  exact β.naturality (μ.app r)

/-- The finite natural quotient comparison preserves arbitrary target coefficients. -/
@[reassoc]
theorem quotientTowerMap_target (p n : ℤ) :
    Functor.whiskerLeft (cokernel (towerAdjacentMap F p n)) β ≫ quotientTowerMap J F p n =
      quotientTowerMap H F p n ≫
        AdjacentQuotient.quotientCoefficientMap (targetCoefficient H J β F) p n := by
  apply (cancel_epi ((postFunctor H).map (cokernel.π (towerAdjacentMap F p n)))).1
  calc
    _ = (((postFunctor H).map (cokernel.π (towerAdjacentMap F p n))) ≫
        Functor.whiskerLeft (cokernel (towerAdjacentMap F p n)) β) ≫
        quotientTowerMap J F p n := (Category.assoc _ _ _).symm
    _ = (Functor.whiskerLeft (sequentialSuccessorTower (tower F p n)) β ≫
        (postFunctor J).map (cokernel.π (towerAdjacentMap F p n))) ≫
        quotientTowerMap J F p n := by rw [post_target_naturality H J β]
    _ = Functor.whiskerLeft (sequentialSuccessorTower (tower F p n)) β ≫
        (successorTowerMap J F p n ≫
          cokernel.π (towerAdjacentMap (mappedDiagram J F) p n)) := by
      rw [Category.assoc, quotientTowerMap_π]
    _ = (successorTowerMap H F p n ≫
        sequentialSuccessorMap (towerCoefficientMap (targetCoefficient H J β F) p n)) ≫
        cokernel.π (towerAdjacentMap (mappedDiagram J F) p n) := by
      rw [← Category.assoc, successorTowerMap_target]
    _ = successorTowerMap H F p n ≫
        (cokernel.π (towerAdjacentMap (mappedDiagram H F) p n) ≫
          AdjacentQuotient.quotientCoefficientMap (targetCoefficient H J β F) p n) := by
      rw [Category.assoc, AdjacentQuotient.π_quotientCoefficientMap]
    _ = (successorTowerMap H F p n ≫
        cokernel.π (towerAdjacentMap (mappedDiagram H F) p n)) ≫
        AdjacentQuotient.quotientCoefficientMap (targetCoefficient H J β F) p n :=
      (Category.assoc _ _ _).symm
    _ = (((postFunctor H).map (cokernel.π (towerAdjacentMap F p n))) ≫
        quotientTowerMap H F p n) ≫
        AdjacentQuotient.quotientCoefficientMap (targetCoefficient H J β F) p n := by
      rw [quotientTowerMap_π]
    _ = _ := Category.assoc _ _ _

/-- The original finite kernel comparison preserves the same target coefficients. -/
@[reassoc]
theorem kernelTowerMap_target (p n : ℤ) :
    Functor.whiskerLeft (kernel (cokernel.π (towerAdjacentMap F p n))) β ≫
        kernelTowerMap J F p n =
      kernelTowerMap H F p n ≫
        AdjacentQuotient.quotientProjectionKernelMap (targetCoefficient H J β F) p n := by
  apply (cancel_mono (kernel.ι
    (cokernel.π (towerAdjacentMap (mappedDiagram J F) p n)))).1
  simp only [Category.assoc, kernelTowerMap_ι, kernelTowerMap_ι_assoc,
    AdjacentQuotient.quotientProjectionKernelMap_ι,
    AdjacentQuotient.quotientProjectionKernelMap_ι_assoc]
  rw [← Category.assoc, ← post_target_naturality H J β, Category.assoc,
    successorTowerMap_target]

section RoosTarget

variable [HasCountableProducts C] [HasCountableProducts D]

/-- The existing raw Roos target comparison preserves the actual finite kernel comparison. -/
@[reassoc]
theorem kernelRoosMap_target (p n : ℤ) :
    β.app (sequentialLimOne (kernel (cokernel.π (towerAdjacentMap F p n)))) ≫
        kernelRoosMap J F p n =
      kernelRoosMap H F p n ≫ sequentialLimOneMap
        (AdjacentQuotient.quotientProjectionKernelMap (targetCoefficient H J β F) p n) := by
  simp only [kernelRoosMap, Category.assoc]
  rw [← Category.assoc, SequentialRoos.cokernelComparison_transformation,
    Category.assoc, ← sequentialLimOneMap_comp, kernelTowerMap_target,
    sequentialLimOneMap_comp, ← Category.assoc]

end RoosTarget

end CochainComplex.DecreasingDiagram.ExactTarget
