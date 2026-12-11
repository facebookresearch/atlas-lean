/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesKernel
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction

/-!
# Actual CE vertical maps onto relative row kernels

The stored term and cycle resolutions give exactness of the augmented
vertical rows after every term and cycles functor. Kernel preservation
then makes the original vertical maps onto those row kernels epic on
terms and cycles. These are the relative epimorphisms used to construct
compatible CE comparison homotopies.
-/

@[expose] public noncomputable section

universe u v uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

private theorem epi_map_kernelLift_of_map_exact
    {E : Type u} [Category.{v} E] [Abelian E]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : E ⥤ D) [F.PreservesZeroMorphisms] (S : ShortComplex E)
    [PreservesLimit (parallelPair S.g 0) F] (hS : (S.map F).Exact) :
    Epi (F.map (kernel.lift S.g S.f S.zero)) := by
  apply (epi_comp_iff_of_isIso (F.map (kernel.lift S.g S.f S.zero))
    (kernelComparison S.g F)).mp
  rw [map_lift_kernelComparison F S.zero]
  exact hS.epi_kernelLift

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The actual vertical complex of whole original-degree rows, restricted
only in the nonnegative resolution direction. -/
def verticalRows : ChainComplex (ChainComplex C ℤ) ℕ :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor (ChainComplex C ℤ)).obj Q.bicomplex.flip

/-- The original augmentation is the final map of the first relative row sequence. -/
def augmentationRowSequence : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (Q.verticalRows.d 1 0) Q.aug (by
    change Q.bicomplex.flip.d 1 0 ≫ Q.aug = 0
    exact Q.verticalMap_aug)

/-- The actual successive vertical row maps form the relative row sequence. -/
def differentialRowSequence (n : ℕ) : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (Q.verticalRows.d (n + 2) (n + 1)) (Q.verticalRows.d (n + 1) n)
    (Q.verticalRows.d_comp_d _ _ _)

/-- The actual ordinary column resolution proves the augmented term sequence exact. -/
theorem augmentationRowSequence_eval_exact (p : ℤ) :
    (Q.augmentationRowSequence.map (eval C (.down ℤ) p)).Exact := by
  have h := (Q.columnResolution p).exact₀
  change (ShortComplex.mk ((colCx Q.bicomplex p).d 1 0)
    ((Q.columnAugmentation p).f 0) _).Exact at h
  rw [Q.columnAugmentation_f_zero] at h
  exact h

/-- The actual ordinary cycle resolution proves the augmented cycle sequence exact. -/
theorem augmentationRowSequence_cycles_exact (p : ℤ) :
    (Q.augmentationRowSequence.map (cyclesFunctor C (.down ℤ) p)).Exact := by
  have h := (Q.cyclesResolution p).exact₀
  change (ShortComplex.mk ((hCycles Q.bicomplex p).d 1 0)
    ((Q.cyclesAugmentation p).f 0) _).Exact at h
  rw [Q.cyclesAugmentation_f_zero] at h
  exact h

/-- The original ordinary column resolution proves every successor term sequence exact. -/
theorem differentialRowSequence_eval_exact (n : ℕ) (p : ℤ) :
    ((Q.differentialRowSequence n).map (eval C (.down ℤ) p)).Exact := by
  exact (Q.columnResolution p).exact_succ n

/-- The original ordinary cycle resolution proves every successor cycle sequence exact. -/
theorem differentialRowSequence_cycles_exact (n : ℕ) (p : ℤ) :
    ((Q.differentialRowSequence n).map (cyclesFunctor C (.down ℤ) p)).Exact := by
  exact (Q.cyclesResolution p).exact_succ n

/-- The first actual vertical map lands in the kernel of the original augmentation. -/
def firstRowToAugmentationKernel : Q.verticalRows.X 1 ⟶ kernel Q.aug :=
  kernel.lift Q.aug (Q.verticalRows.d 1 0) Q.augmentationRowSequence.zero

@[reassoc (attr := simp)]
theorem firstRowToAugmentationKernel_ι :
    Q.firstRowToAugmentationKernel ≫ kernel.ι Q.aug = Q.verticalRows.d 1 0 :=
  kernel.lift_ι _ _ _

/-- The first relative row map is epic on every original term. -/
instance firstRowToAugmentationKernel_epi_f (p : ℤ) :
    Epi (Q.firstRowToAugmentationKernel.f p) := by
  change Epi ((eval C (.down ℤ) p).map
    (kernel.lift Q.aug (Q.verticalRows.d 1 0) Q.augmentationRowSequence.zero))
  exact epi_map_kernelLift_of_map_exact (eval C (.down ℤ) p)
    Q.augmentationRowSequence (Q.augmentationRowSequence_eval_exact p)

/-- Cycles/kernel compatibility makes the first relative row map epic on cycles. -/
instance firstRowToAugmentationKernel_epi_cyclesMap (p : ℤ) :
    Epi (cyclesMap Q.firstRowToAugmentationKernel p) := by
  letI := cyclesFunctor_preservesKernel Q.aug p
  change Epi ((cyclesFunctor C (.down ℤ) p).map
    (kernel.lift Q.aug (Q.verticalRows.d 1 0) Q.augmentationRowSequence.zero))
  exact epi_map_kernelLift_of_map_exact (cyclesFunctor C (.down ℤ) p)
    Q.augmentationRowSequence (Q.augmentationRowSequence_cycles_exact p)

/-- Every actual successor vertical map lands in the preceding vertical kernel. -/
def successorRowToDifferentialKernel (n : ℕ) :
    Q.verticalRows.X (n + 2) ⟶ kernel (Q.verticalRows.d (n + 1) n) :=
  kernel.lift (Q.verticalRows.d (n + 1) n) (Q.verticalRows.d (n + 2) (n + 1))
    (Q.differentialRowSequence n).zero

@[reassoc (attr := simp)]
theorem successorRowToDifferentialKernel_ι (n : ℕ) :
    Q.successorRowToDifferentialKernel n ≫ kernel.ι (Q.verticalRows.d (n + 1) n) =
      Q.verticalRows.d (n + 2) (n + 1) := kernel.lift_ι _ _ _

/-- Each actual successor relative row map is epic on terms. -/
instance successorRowToDifferentialKernel_epi_f (n : ℕ) (p : ℤ) :
    Epi ((Q.successorRowToDifferentialKernel n).f p) := by
  change Epi ((eval C (.down ℤ) p).map (kernel.lift (Q.verticalRows.d (n + 1) n)
    (Q.verticalRows.d (n + 2) (n + 1)) (Q.differentialRowSequence n).zero))
  exact epi_map_kernelLift_of_map_exact (eval C (.down ℤ) p)
    (Q.differentialRowSequence n) (Q.differentialRowSequence_eval_exact n p)

/-- Cycles/kernel compatibility makes each successor relative row map epic on cycles. -/
instance successorRowToDifferentialKernel_epi_cyclesMap (n : ℕ) (p : ℤ) :
    Epi (cyclesMap (Q.successorRowToDifferentialKernel n) p) := by
  letI := cyclesFunctor_preservesKernel (Q.verticalRows.d (n + 1) n) p
  change Epi ((cyclesFunctor C (.down ℤ) p).map
    (kernel.lift (Q.verticalRows.d (n + 1) n) (Q.verticalRows.d (n + 2) (n + 1))
      (Q.differentialRowSequence n).zero))
  exact epi_map_kernelLift_of_map_exact (cyclesFunctor C (.down ℤ) p)
    (Q.differentialRowSequence n) (Q.differentialRowSequence_cycles_exact n p)

end CategoryTheory.CartanEilenbergResolutionInt
