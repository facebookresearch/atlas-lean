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

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageSubcomplex

/-!
# Categorical coradical-stage naturality

For comonoid morphisms `u : C ⟶ D` preserving the coaugmentation
(`ηC ≫ u = ηD`) with `IsRedComul` witnesses on both sides, the finite
canonical iterates are natural: `u ≫ redComulPowFrom ΔbarD n` equals
`redComulPowFrom ΔbarC n ≫ tensorPowMap u (n + 1)` by induction using
`redComulCandidate_naturality` and `tensorHom` composition, with the
degree-zero case from unitor naturality. The iterate square then induces a
map between the fixed categorical stage kernels via `kernel.map`, with its
inclusion computation.

## Maps and computation laws

* `redComulPowFrom_naturality`: iterate naturality over a coaugmentation-
  preserving comonoid map, via `redComulCandidate_naturality`,
  `tensorPowMap`, and `tensorHom` composition.
* `stageKernelMap`: induced map between stage kernels over the iterate
  square via `kernel.map`.
* `stageKernelMap_ι`: inclusion computation for the induced stage map via
  `kernel.lift_ι`.
* `stageKernelMap_id`: identity law for the induced stage map (covariant
  orientation: coaugmentation witness postcomposed `Category.comp_id`).
* `stageKernelMap_comp`: composition law for the induced stage map (covariant
  orientation: `ηC ≫ (u ≫ v)` witness via `← Category.assoc`).


-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C D : CochainComplex (ModuleCat R) ℤ}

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

variable [ComonObj C] [ComonObj D]

/-- Naturality of the finite reduced-comultiplication iterates over a
coaugmentation-preserving comonoid map: the base case is unitor naturality
and the step uses `redComulCandidate_naturality` with `tensorHom`
composition. -/
theorem redComulPowFrom_naturality
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) (n : ℕ) :
    u ≫ redComulPowFrom ΔbarD n =
      redComulPowFrom ΔbarC n ≫ tensorPowMap u (n + 1) := by
  induction n with
  | zero =>
    simp only [redComulPowFrom_zero, tensorPowMap_succ, tensorPowMap_zero]
    have hbridgeC : (HomologicalComplex.leftUnitor C).symm.hom =
      (λ_ C).inv := rfl
    have hbridgeD : (HomologicalComplex.leftUnitor D).symm.hom =
      (λ_ D).inv := rfl
    have hnat := MonoidalCategory.leftUnitor_inv_naturality u
    have e : (𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ u) =
        HomologicalComplex.tensorHom (𝟙 _) u := rfl
    rw [hbridgeD, hbridgeC]
    rw [e] at hnat
    exact hnat
  | succ n ih =>
    have hΔ : u ≫ ΔbarD =
        ΔbarC ≫ HomologicalComplex.tensorHom u u :=
      redComulCandidate_naturality hRedC hRedD u hη
    have hPowC : redComulPowFrom ΔbarC (n + 1) =
        ΔbarC ≫ HomologicalComplex.tensorHom (redComulPowFrom ΔbarC n) (𝟙 C) := rfl
    have hPowD : redComulPowFrom ΔbarD (n + 1) =
        ΔbarD ≫ HomologicalComplex.tensorHom (redComulPowFrom ΔbarD n) (𝟙 D) := rfl
    have hMapS : tensorPowMap u (n + 1 + 1) =
        HomologicalComplex.tensorHom (tensorPowMap u (n + 1)) u := rfl
    rw [hPowC, hPowD, hMapS]
    calc u ≫ (ΔbarD ≫ HomologicalComplex.tensorHom
            (redComulPowFrom ΔbarD n) (𝟙 D)) =
          (u ≫ ΔbarD) ≫ HomologicalComplex.tensorHom
            (redComulPowFrom ΔbarD n) (𝟙 D) := by
          rw [Category.assoc]
      _ = (ΔbarC ≫ HomologicalComplex.tensorHom u u) ≫
            HomologicalComplex.tensorHom
              (redComulPowFrom ΔbarD n) (𝟙 D) := by
          rw [hΔ]
      _ = ΔbarC ≫ HomologicalComplex.tensorHom
            (u ≫ redComulPowFrom ΔbarD n) u := by
          rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom]
          simp only [Category.comp_id]
      _ = ΔbarC ≫ HomologicalComplex.tensorHom
            (redComulPowFrom ΔbarC n ≫ tensorPowMap u (n + 1))
            u := by
          rw [ih]
      _ = ΔbarC ≫ HomologicalComplex.tensorHom
            (redComulPowFrom ΔbarC n) (𝟙 C) ≫
            HomologicalComplex.tensorHom (tensorPowMap u (n + 1)) u := by
          rw [HomologicalComplex.tensorHom_comp_tensorHom]
          simp only [Category.id_comp]

/-- Induced map between fixed stage kernels over the iterate naturality
square via `kernel.map`. -/
noncomputable def stageKernelMap
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) (n : ℕ) :
    IsInFilt.stageSubcomplex ΔbarC n ⟶ IsInFilt.stageSubcomplex ΔbarD n :=
  kernel.map (redComulPowFrom ΔbarC (n + 1)) (redComulPowFrom ΔbarD (n + 1))
    u (tensorPowMap u ((n + 1) + 1))
    (redComulPowFrom_naturality hRedC hRedD u hη (n + 1)).symm

/-- Inclusion computation for the induced stage-kernel map. -/
theorem stageKernelMap_ι
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) (n : ℕ) :
    stageKernelMap hRedC hRedD u hη n ≫ IsInFilt.stageSubcomplexι ΔbarD n =
      IsInFilt.stageSubcomplexι ΔbarC n ≫ u := by
  unfold stageKernelMap IsInFilt.stageSubcomplexι
  exact kernel.lift_ι _ _ _

/-- Identity law for the induced stage-kernel map (covariant orientation:
coaugmentation witness is postcomposed `Category.comp_id`). -/
theorem stageKernelMap_id
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul η Δbar) (n : ℕ) :
    stageKernelMap h h (𝟙 C) (Category.comp_id η) n = 𝟙 _ := by
  have hEq : stageKernelMap h h (𝟙 C) (Category.comp_id η) n ≫
      IsInFilt.stageSubcomplexι Δbar n =
      𝟙 _ ≫ IsInFilt.stageSubcomplexι Δbar n := by
    rw [stageKernelMap_ι, Category.comp_id, Category.id_comp]
  unfold IsInFilt.stageSubcomplex IsInFilt.stageSubcomplexι at *
  exact Fork.IsLimit.hom_ext (kernelIsKernel (redComulPowFrom Δbar (n + 1))) hEq

/-- Composition law for the induced stage-kernel map (covariant orientation:
`ηC ≫ (u ≫ v)` witness via `← Category.assoc`). -/
theorem stageKernelMap_comp
    {E : CochainComplex (ModuleCat R) ℤ} [ComonObj E]
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D)
    (ηE : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ E)
    (ΔbarC : C ⟶ HomologicalComplex.tensorObj C C)
    (ΔbarD : D ⟶ HomologicalComplex.tensorObj D D)
    (ΔbarE : E ⟶ HomologicalComplex.tensorObj E E)
    (hC : IsRedComul ηC ΔbarC) (hD : IsRedComul ηD ΔbarD)
    (hE : IsRedComul ηE ΔbarE)
    (u : C ⟶ D) (v : D ⟶ E) [IsComonHom u] [IsComonHom v]
    (huv1 : ηC ≫ u = ηD) (huv2 : ηD ≫ v = ηE) (n : ℕ) :
    stageKernelMap hC hD u huv1 n ≫ stageKernelMap hD hE v huv2 n =
      stageKernelMap hC hE (u ≫ v) (by rw [← Category.assoc, huv1, huv2]) n := by
  have hEq : (stageKernelMap hC hD u huv1 n ≫ stageKernelMap hD hE v huv2 n) ≫
      IsInFilt.stageSubcomplexι ΔbarE n =
      stageKernelMap hC hE (u ≫ v) (by rw [← Category.assoc, huv1, huv2]) n ≫
        IsInFilt.stageSubcomplexι ΔbarE n := by
    rw [Category.assoc, stageKernelMap_ι, ← Category.assoc,
      stageKernelMap_ι, Category.assoc, stageKernelMap_ι]
  unfold IsInFilt.stageSubcomplex IsInFilt.stageSubcomplexι at *
  exact Fork.IsLimit.hom_ext (kernelIsKernel (redComulPowFrom ΔbarE (n + 1))) hEq

end CochainComplex
