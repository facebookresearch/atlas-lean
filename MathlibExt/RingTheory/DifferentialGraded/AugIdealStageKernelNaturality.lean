/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.AugIdealFunctoriality

/-!
# Naturality of the original finite-stage kernel comparison

The quotient projection square of an augmentation-preserving monoid morphism
induces the native map between the kernels of the original finite quotient
projections. Its inclusion formula determines the map, with identity and
composition laws.

The image filtration stage maps commute with these kernel maps through the
original stage-to-kernel comparisons. The proof uses their actual inclusion
characteristics, so the naturality square retains both the image-stage and
kernel constructions already supplied by the finite augmentation APIs.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {A B : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [MonObj A] [MonObj B]

variable [HasImages (CochainComplex (ModuleCat R) ℤ)]

/-- Induced map between kernels of the finite quotient projections, over the
landed quotient projection square via `kernel.map`. -/
noncomputable def augIdealQuotientKernelMap
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    kernel (augIdealQuotientπ ε_A μbar_A hA n) ⟶
      kernel (augIdealQuotientπ ε_B μbar_B hB n) :=
  kernel.map (augIdealQuotientπ ε_A μbar_A hA n)
    (augIdealQuotientπ ε_B μbar_B hB n)
    (augIdealMap ε_A ε_B φ hε)
    (augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n)
    (augIdealQuotientFunctorMap_π ε_A ε_B μbar_A μbar_B hA hB φ hε n)

omit [HasImages (CochainComplex (ModuleCat R) ℤ)] in
/-- Inclusion computation for the induced kernel map. -/
theorem augIdealQuotientKernelMap_ι
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealQuotientKernelMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
        kernel.ι (augIdealQuotientπ ε_B μbar_B hB n) =
      kernel.ι (augIdealQuotientπ ε_A μbar_A hA n) ≫
        augIdealMap ε_A ε_B φ hε := by
  unfold augIdealQuotientKernelMap
  exact kernel.lift_ι _ _ _

omit [HasImages (CochainComplex (ModuleCat R) ℤ)] in
/-- Identity law for the induced kernel map. -/
theorem augIdealQuotientKernelMap_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealQuotientKernelMap ε ε μbar μbar h h (𝟙 A) (Category.id_comp ε) n =
      𝟙 _ := by
  apply (cancel_mono (kernel.ι (augIdealQuotientπ ε μbar h n))).1
  rw [augIdealQuotientKernelMap_ι, augIdealMap_id, Category.comp_id,
    Category.id_comp]

omit [HasImages (CochainComplex (ModuleCat R) ℤ)] in
/-- Composition law for the induced kernel map. -/
theorem augIdealQuotientKernelMap_comp
    {C : CochainComplex (ModuleCat R) ℤ} [MonObj C]
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (μbar_C : HomologicalComplex.tensorObj C C ⟶ C)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (hC : IsRedMul ε_C μbar_C)
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ]
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B) (n : ℕ) :
    augIdealQuotientKernelMap ε_A ε_B μbar_A μbar_B hA hB φ hφ n ≫
        augIdealQuotientKernelMap ε_B ε_C μbar_B μbar_C hB hC ψ hψ n =
      augIdealQuotientKernelMap ε_A ε_C μbar_A μbar_C hA hC (φ ≫ ψ)
        (by rw [Category.assoc, hψ, hφ]) n := by
  apply (cancel_mono (kernel.ι (augIdealQuotientπ ε_C μbar_C hC n))).1
  rw [Category.assoc, augIdealQuotientKernelMap_ι, ← Category.assoc,
    augIdealQuotientKernelMap_ι, Category.assoc, augIdealMap_comp,
    augIdealQuotientKernelMap_ι]

/-- The stage kernel lifts commute with the induced kernel map and the stage
map: the square with the two `augFiltStage_kernelLift` sides closes. -/
theorem augFiltStage_kernel_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augFiltStage_kernelLift ε_A μbar_A hA n ≫
        augIdealQuotientKernelMap ε_A ε_B μbar_A μbar_B hA hB φ hε n =
      augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
        augFiltStage_kernelLift ε_B μbar_B hB n := by
  have hK := augIdealQuotientKernelMap_ι ε_A ε_B μbar_A μbar_B hA hB φ hε n
  have hLA := augFiltStage_kernelLift_ι ε_A μbar_A hA n
  have hLB := augFiltStage_kernelLift_ι ε_B μbar_B hB n
  have hS := augIdealStageMap_ι ε_A ε_B μbar_A μbar_B hA hB φ hε n
  apply (cancel_mono (kernel.ι (augIdealQuotientπ ε_B μbar_B hB n))).1
  calc (augFiltStage_kernelLift ε_A μbar_A hA n ≫
          augIdealQuotientKernelMap ε_A ε_B μbar_A μbar_B hA hB φ hε n) ≫
          kernel.ι (augIdealQuotientπ ε_B μbar_B hB n)
        = augFiltStage_kernelLift ε_A μbar_A hA n ≫
            (augIdealQuotientKernelMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
              kernel.ι (augIdealQuotientπ ε_B μbar_B hB n)) := by
          rw [Category.assoc]
      _ = augFiltStage_kernelLift ε_A μbar_A hA n ≫
            (kernel.ι (augIdealQuotientπ ε_A μbar_A hA n) ≫
              augIdealMap ε_A ε_B φ hε) := by
          rw [hK]
      _ = (augFiltStage_kernelLift ε_A μbar_A hA n ≫
            kernel.ι (augIdealQuotientπ ε_A μbar_A hA n)) ≫
            augIdealMap ε_A ε_B φ hε := by
          rw [← Category.assoc]
      _ = CochainComplex.augFiltStageι ε_A μbar_A hA n ≫
            augIdealMap ε_A ε_B φ hε := by
          rw [hLA]
      _ = augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
            CochainComplex.augFiltStageι ε_B μbar_B hB n := by
          rw [hS]
      _ = augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
            (augFiltStage_kernelLift ε_B μbar_B hB n ≫
              kernel.ι (augIdealQuotientπ ε_B μbar_B hB n)) := by
          rw [hLB]
      _ = (augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
            augFiltStage_kernelLift ε_B μbar_B hB n) ≫
            kernel.ι (augIdealQuotientπ ε_B μbar_B hB n) := by
          rw [← Category.assoc]

end CochainComplex
