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

public import MathlibExt.RingTheory.DifferentialGraded.AugIdealPowers

/-!
# Image filtration stages of the augmentation ideal

Each stage is the categorical image of its original lifted finite power map,
with the native epimorphic image factor and monic inclusion. The adjacent
power triangle gives a descending stage map by the image universal property.
Its inclusion, factor and uniqueness equations keep the original power maps.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {A : CochainComplex (ModuleCat R) ℤ}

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

variable [MonObj A]
variable [HasImages (CochainComplex (ModuleCat R) ℤ)]

/-- Nth filtration stage as the categorical image of the lifted power map. -/
noncomputable def augFiltStage
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) : CochainComplex (ModuleCat R) ℤ :=
  Limits.image (augIdealPowMap ε μbar h n)

/-- Mono inclusion of the stage into the augmentation ideal. -/
noncomputable def augFiltStageι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augFiltStage ε μbar h n ⟶ augIdeal ε :=
  Limits.image.ι _

instance augFiltStageι_mono
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    Mono (augFiltStageι ε μbar h n) := by
  unfold augFiltStageι
  exact (Image.monoFactorisation _).m_mono

/-- Factor from the tensor power onto the stage. -/
noncomputable def augFiltStageFactor
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    tensorPowObj (augIdeal ε) (n + 1) ⟶ augFiltStage ε μbar h n :=
  Limits.factorThruImage _

instance augFiltStageFactor_epi
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    Epi (augFiltStageFactor ε μbar h n) := by
  unfold augFiltStageFactor
  exact (strongEpi_factorThruImage_of_strongEpiMonoFactorisation
    (Abelian.imageStrongEpiMonoFactorisation (augIdealPowMap ε μbar h n))).epi

/-- Stage factorization computation via the image universal property. -/
theorem augFiltStage_fac
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augFiltStageFactor ε μbar h n ≫ augFiltStageι ε μbar h n =
      augIdealPowMap ε μbar h n :=
  Limits.image.fac _

/-- Descending stage map from the image universal property. The `fac` field is
the landed power-factor triangle, made explicit through the stage factor. -/
noncomputable def augFiltDesc
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augFiltStage ε μbar h (n + 1) ⟶ augFiltStage ε μbar h n :=
  Limits.image.lift
    { I := augFiltStage ε μbar h n
      m := augFiltStageι ε μbar h n
      e := augIdealPowFactor ε μbar h n ≫ augFiltStageFactor ε μbar h n
      fac := by
        rw [Category.assoc, augFiltStage_fac]
        exact augIdealPowFactor_triangle ε μbar h n }

/-- Inclusion compatibility for the descending stage maps. -/
theorem augFiltDesc_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augFiltDesc ε μbar h n ≫ augFiltStageι ε μbar h n =
      augFiltStageι ε μbar h (n + 1) :=
  Limits.image.lift_fac _

/-- Factor coherence: projecting then descending equals factoring on powers
then projecting. Needed for the later tower. -/
theorem augFiltDesc_factor
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augFiltStageFactor ε μbar h (n + 1) ≫ augFiltDesc ε μbar h n =
      augIdealPowFactor ε μbar h n ≫ augFiltStageFactor ε μbar h n :=
  Limits.image.fac_lift _

/-- Uniqueness for the descending stage maps via the image universal property. -/
theorem augFiltDesc_unique
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    (g : augFiltStage ε μbar h (n + 1) ⟶ augFiltStage ε μbar h n)
    (hg : g ≫ augFiltStageι ε μbar h n = augFiltStageι ε μbar h (n + 1)) :
    g = augFiltDesc ε μbar h n := by
  apply (cancel_mono (augFiltStageι ε μbar h n)).1
  rw [augFiltDesc_ι]
  exact hg

end CochainComplex
