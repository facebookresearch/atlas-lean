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

public import MathlibExt.RingTheory.DifferentialGraded.AugIdealAdicCompletion
public import MathlibExt.RingTheory.DifferentialGraded.AugIdealFiltrationStages

/-!
# The augmentation ideal and its adic comparison

The original finite quotient projections form a cone with point the
augmentation ideal. The induced comparison to the completion retains each
projection. Adic separatedness is monicity of this comparison, and adic
completeness is its invertibility, for the stated reduced multiplication data
and the limit of the specific quotient tower.

The quotientwise cancellation criteria describe separatedness on actual
morphisms. A morphism killed by one quotient projection factors through its
kernel. The image of the corresponding finite power identifies with this
kernel through its original inclusion and the native abelian image chart.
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

/-- Canonical cone on the finite quotient tower with point the augmentation
ideal, via the pinned `NatTrans.ofOpSequence` adjacent-naturality
constructor and the existing `augIdealQuotient_π_map` triangle. No
arbitrary-arrow coherence is reproved here. -/
noncomputable def augIdealAdicCone
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    Cone (augIdealQuotientTower ε μbar h) where
  pt := augIdeal ε
  π := NatTrans.ofOpSequence
    (fun n => augIdealQuotientπ ε μbar h n) (fun n => by
      simp only [Functor.const_obj_map, augIdealQuotientTower_map_succ]
      exact (augIdealQuotient_π_map ε μbar h n).symm)

/-- Computation of the canonical cone legs as the quotient projections. -/
@[simp]
theorem augIdealAdicCone_π
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    (augIdealAdicCone ε μbar h).π.app ⟨n⟩ =
      augIdealQuotientπ ε μbar h n :=
  rfl

/-- Canonical comparison from the augmentation ideal into its adic
completion, as the existing completion lift of the canonical cone. -/
noncomputable def augIdealAdicCompletionMap
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] :
    augIdeal ε ⟶ augIdealAdicCompletion ε μbar h :=
  augIdealAdicCompletion_lift ε μbar h (augIdealAdicCone ε μbar h)

/-- Every-stage projection formula for the canonical comparison. -/
theorem augIdealAdicCompletionMap_π
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] (n : ℕ) :
    augIdealAdicCompletionMap ε μbar h ≫
      augIdealAdicCompletionπ ε μbar h n =
      augIdealQuotientπ ε μbar h n := by
  change augIdealAdicCompletion_lift ε μbar h (augIdealAdicCone ε μbar h) ≫
      augIdealAdicCompletionπ ε μbar h n =
      augIdealQuotientπ ε μbar h n
  rw [augIdealAdicCompletion_lift_π, augIdealAdicCone_π]

/-- Adically separated means `Mono` of the canonical comparison into the
adic completion. No completeness, topology, or convergence is claimed. -/
def IsAugIdealAdicallySeparated
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] : Prop :=
  Mono (augIdealAdicCompletionMap ε μbar h)

/-- Adically complete means `IsIso` of the canonical comparison into the
adic completion. No topology or convergence is claimed. -/
def IsAugIdealAdicallyComplete
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] : Prop :=
  IsIso (augIdealAdicCompletionMap ε μbar h)

/-- Complete implies separated, by the pinned `IsIso.mono_of_iso` reuse:
an isomorphism is monic. -/
theorem IsAugIdealAdicallyComplete.to_separated
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)]
    (hc : IsAugIdealAdicallyComplete ε μbar h) :
    IsAugIdealAdicallySeparated ε μbar h := by
  unfold IsAugIdealAdicallySeparated IsAugIdealAdicallyComplete at *
  exact @IsIso.mono_of_iso _ _ _ _ _ hc

/-- Separatedness iff the finite quotient projections are jointly monic on
pairs of maps. `Mono` of the comparison unfolds through the every-stage
projection formula and limit hom-extensionality; no second tower, image
stage, or kernel object is needed. -/
theorem IsAugIdealAdicallySeparated_iff_forall_quotient_cancel
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] :
    IsAugIdealAdicallySeparated ε μbar h ↔
      ∀ (X : CochainComplex (ModuleCat R) ℤ) (f f' : X ⟶ augIdeal ε),
        (∀ n, f ≫ augIdealQuotientπ ε μbar h n =
          f' ≫ augIdealQuotientπ ε μbar h n) → f = f' := by
  constructor
  · intro hsep X f f' hall
    unfold IsAugIdealAdicallySeparated at hsep
    obtain ⟨hcan⟩ := hsep
    apply hcan
    refine augIdealAdicCompletion_hom_ext ε μbar h (fun n => ?_)
    simpa only [Category.assoc, augIdealAdicCompletionMap_π] using hall n
  · intro hjoint
    change Mono (augIdealAdicCompletionMap ε μbar h)
    constructor
    intro Z g h' e
    apply hjoint
    intro n
    have e' : (g ≫ augIdealAdicCompletionMap ε μbar h) ≫
        augIdealAdicCompletionπ ε μbar h n =
        (h' ≫ augIdealAdicCompletionMap ε μbar h) ≫
        augIdealAdicCompletionπ ε μbar h n := by rw [e]
    simpa only [Category.assoc, augIdealAdicCompletionMap_π] using e'

/-- Separatedness iff every map killed by all quotient projections is zero.
The pair form above through preadditive subtraction; the statement itself
stays subtraction-free on each side. -/
theorem IsAugIdealAdicallySeparated_iff_forall_quotient_killed_eq_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] :
    IsAugIdealAdicallySeparated ε μbar h ↔
      ∀ (X : CochainComplex (ModuleCat R) ℤ) (f : X ⟶ augIdeal ε),
        (∀ n, f ≫ augIdealQuotientπ ε μbar h n = 0) → f = 0 := by
  constructor
  · intro hsep X f hall
    have hcan :=
      (IsAugIdealAdicallySeparated_iff_forall_quotient_cancel ε μbar h).mp hsep
    apply hcan X f 0
    intro n
    rw [hall n, zero_comp]
  · intro hzero
    rw [IsAugIdealAdicallySeparated_iff_forall_quotient_cancel ε μbar h]
    intro X f f' hall
    have hsub : ∀ n, (f - f') ≫ augIdealQuotientπ ε μbar h n = 0 := by
      intro n
      rw [Preadditive.sub_comp, hall n, sub_self]
    have h0 : f - f' = 0 := hzero X (f - f') hsub
    exact sub_eq_zero.mp h0

/-- A map is killed by one quotient projection iff it factors through its
kernel, by the abelian kernel universal property; still no stages and no
second limit. -/
theorem killed_quotient_iff_kernel_factor
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    (X : CochainComplex (ModuleCat R) ℤ)
    (f : X ⟶ augIdeal ε) (n : ℕ) :
    f ≫ augIdealQuotientπ ε μbar h n = 0 ↔
      ∃ g : X ⟶ kernel (augIdealQuotientπ ε μbar h n),
        g ≫ kernel.ι (augIdealQuotientπ ε μbar h n) = f := by
  constructor
  · intro h0
    exact ⟨kernel.lift _ _ h0, kernel.lift_ι _ _ _⟩
  · rintro ⟨g, hg⟩
    rw [← hg, Category.assoc, kernel.condition, comp_zero]

/-- Stage inclusion is killed by the finite quotient projection. The power
map factors as stage factor then inclusion (`augFiltStage_fac`) and is
killed by the projection (`augIdealQuotient_condition`); image epi
cancellation gives the stage vanish. -/
theorem augFiltStage_quotient_vanish
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    [HasImages (CochainComplex (ModuleCat R) ℤ)] :
    augFiltStageι ε μbar h n ≫ augIdealQuotientπ ε μbar h n = 0 := by
  have hfac := augFiltStage_fac ε μbar h n
  have hcond := augIdealQuotient_condition ε μbar h n
  have hcomp : augFiltStageFactor ε μbar h n ≫
      (augFiltStageι ε μbar h n ≫ augIdealQuotientπ ε μbar h n) = 0 := by
    rw [← Category.assoc, hfac, hcond]
  have heq : augFiltStageFactor ε μbar h n ≫
      (augFiltStageι ε μbar h n ≫ augIdealQuotientπ ε μbar h n) =
      augFiltStageFactor ε μbar h n ≫
        (0 : augFiltStage ε μbar h n ⟶ augIdealQuotient ε μbar h n) := by
    rw [hcomp, comp_zero]
  unfold augFiltStageFactor at heq
  exact Limits.image.ext _ heq

/-- Induced map from the filtration stage to the kernel of the finite
quotient projection, via the kernel universal property. -/
noncomputable def augFiltStage_kernelLift
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    [HasImages (CochainComplex (ModuleCat R) ℤ)] :
    augFiltStage ε μbar h n ⟶ kernel (augIdealQuotientπ ε μbar h n) :=
  kernel.lift _ _ (augFiltStage_quotient_vanish ε μbar h n)

/-- Inclusion triangle for the stage kernel lift. -/
theorem augFiltStage_kernelLift_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    [HasImages (CochainComplex (ModuleCat R) ℤ)] :
    augFiltStage_kernelLift ε μbar h n ≫
      kernel.ι (augIdealQuotientπ ε μbar h n) =
      augFiltStageι ε μbar h n :=
  kernel.lift_ι _ _ _

/-- Stage-kernel comparison is an isomorphism: the committed lift is the
inverse of the pinned `Abelian.imageIsoImage`. No second iso, tower, limit,
or intersection claim. -/
instance augFiltStage_kernelLift_isIso
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    [HasImages (CochainComplex (ModuleCat R) ℤ)] :
    IsIso (augFiltStage_kernelLift ε μbar h n) := by
  have h_eq : augFiltStage_kernelLift ε μbar h n =
      (Abelian.imageIsoImage (augIdealPowMap ε μbar h n)).inv := by
    unfold augFiltStage_kernelLift augFiltStage augFiltStageι
      augIdealQuotientπ
    rw [Abelian.imageIsoImage_inv]
    rfl
  rw [h_eq]
  exact Iso.isIso_inv _

end CochainComplex
