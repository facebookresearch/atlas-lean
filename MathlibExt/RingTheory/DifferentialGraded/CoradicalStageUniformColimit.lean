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

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageStabilization
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Uniform-stage colimits

For a candidate `Δbar : C ⟶ C ⊗ C`, a uniform vanishing stage
`redComulPowFrom Δbar (N + 1) = 0` forces the covariant `ℕ`-diagram to be
eventually constant from `N`: every general forward map from `N` is already
an isomorphism by `IsInFilt.stageMono_isIso_of_uniform`, bridged from
`stageDiagram.map` via `IsInFilt.stageFiltration_diagram_map`. The stage
inclusions into `C` form a cocone with vertex `C` via the canonical
`(IsInFilt.stageFiltration Δbar).ι`, and that cocone is a colimit cocone when
the leg at `N` is an isomorphism, by the pinned
`Functor.IsEventuallyConstantFrom.isColimitOfIsIso`.

## Maps and computation laws

* `IsInFilt.stageUniformCocone`: stage-inclusion cocone with vertex `C`.
* `IsInFilt.stageUniformCocone_ι`: leg computation (`rfl`).
* `IsInFilt.stageDiagram_isEventuallyConstantFrom_of_uniform`: `ℕ`-diagram
  eventually constant from `N` under `redComulPowFrom Δbar (N + 1) = 0`.
* `IsInFilt.stageUniformCocone_isColimit_of_uniform`: conditional `IsColimit`
  via `isColimitOfIsIso` and the leg iso at `N`.


-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C : CochainComplex (ModuleCat R) ℤ}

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

variable [ComonObj C]

/-- Stage-inclusion cocone with vertex `C`, via the canonical `Filtration.ι`
of `IsInFilt.stageFiltration Δbar`. No arbitrary-arrow coherence is reproved
here. -/
noncomputable def IsInFilt.stageUniformCocone
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    Cocone (IsInFilt.stageDiagram Δbar) where
  pt := C
  ι := (IsInFilt.stageFiltration Δbar).ι

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Computation of the uniform cocone legs as the stage inclusions. -/
@[simp]
theorem IsInFilt.stageUniformCocone_ι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) :
    (IsInFilt.stageUniformCocone Δbar).ι.app n =
      IsInFilt.stageSubcomplexι Δbar n :=
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- The covariant `ℕ`-diagram is eventually constant from a uniform bound: every
forward map from the bound is the canonical general stage inclusion, hence an
isomorphism. -/
theorem IsInFilt.stageDiagram_isEventuallyConstantFrom_of_uniform
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (N : ℕ)
    (hN : redComulPowFrom Δbar (N + 1) = 0) :
    (IsInFilt.stageDiagram Δbar).IsEventuallyConstantFrom N := by
  intro j f
  have hle : N ≤ j := leOfHom f
  have hf : f = homOfLE hle := Subsingleton.elim _ _
  rw [hf]
  unfold IsInFilt.stageDiagram
  rw [IsInFilt.stageFiltration_diagram_map]
  exact IsInFilt.stageMono_isIso_of_uniform Δbar N j hle hN

/-- Conditional colimit: under a uniform bound the stage-inclusion cocone is a
colimit cocone, since the diagram is eventually constant from the bound and the
bound leg is an isomorphism. -/
noncomputable def IsInFilt.stageUniformCocone_isColimit_of_uniform
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (N : ℕ)
    (hN : redComulPowFrom Δbar (N + 1) = 0) :
    IsColimit (IsInFilt.stageUniformCocone Δbar) := by
  have hev :=
    IsInFilt.stageDiagram_isEventuallyConstantFrom_of_uniform Δbar N hN
  haveI hleg : IsIso ((IsInFilt.stageUniformCocone Δbar).ι.app N) := by
    rw [IsInFilt.stageUniformCocone_ι]
    exact IsInFilt.stageSubcomplexι_isIso Δbar N hN
  exact hev.isColimitOfIsIso (IsInFilt.stageUniformCocone Δbar)

end CochainComplex
