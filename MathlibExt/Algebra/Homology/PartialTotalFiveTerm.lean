/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalLowDegreeFiltration
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The five-term exact sequence of a first-quadrant partial total
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

Page three identifies the source and target of `d₂` with its kernel and
cokernel. The degree-two filtration quotient surjects onto the former;
the latter is the first-column image in degree-one total homology.
The remaining degree-one quotient is the stable object `(1,0)`.

The resulting sequence is
`H₂(Tot B) → E²₂₀ → E²₀₁ → H₁(Tot B) → E²₁₀ → 0`,
with abutment objects expressed as spectral endpoint homology. Its
transgression is the second-page differential of the same partial total.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "S" => X.spectralSequence core
local notation "d₂" => CategoryTheory.SpectralSequence.firstQuadrantD2 S

/-- The degree-two edge, through the kernel on page three. -/
def partialTotalFiveTermFirst : X.stableIntervalAbutment (-2) ⟶ (S.page 2).X (2, 0) :=
  B.partialTotalH2LastColumnProjection ≫
    CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion S

private def d2CokernelToAbutment : cokernel d₂ ⟶ X.stableIntervalAbutment (-1) :=
  (CategoryTheory.SpectralSequence.firstQuadrantD2CokernelIso S).inv ≫
    B.partialTotalH1FirstColumnIso.hom ≫
      image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt))

private instance d2CokernelToAbutment_mono : Mono (d2CokernelToAbutment B) := by
  unfold d2CokernelToAbutment
  infer_instance

/-- The degree-one edge from the vertical-axis page-two object. -/
def partialTotalFiveTermThird : (S.page 2).X (0, 1) ⟶ X.stableIntervalAbutment (-1) :=
  cokernel.π d₂ ≫ d2CokernelToAbutment B

/-- The degree-one edge to the horizontal-axis page-two object. -/
def partialTotalFiveTermLast : X.stableIntervalAbutment (-1) ⟶ (S.page 2).X (1, 0) :=
  cokernel.π (image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt))) ≫
    B.partialTotalH1QuotientIso.inv

/-- The vertical-axis edge is the native page-three cokernel projection followed by its image. -/
lemma partialTotalFiveTermThird_eq :
    B.partialTotalFiveTermThird =
      CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection S ≫
        B.partialTotalH1FirstColumnIso.hom ≫
          image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt)) := by
  simp only [partialTotalFiveTermThird, d2CokernelToAbutment,
    CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection, Category.assoc]

/-- On the full degree-one last-stage image, the horizontal edge is its stable quotient projection. -/
@[reassoc]
lemma partialTotalImageInclusion_comp_FiveTermLast :
    image.ι (X.stableIntervalStepToAbutment (-1) (1 : EInt)) ≫
        B.partialTotalFiveTermLast =
      cokernel.π (X.stableIntervalImageMap (-1) (show (0 : EInt) ≤ 1 by decide)) ≫
        (B.partialTotalStablePageImageCokernelIso 2 (by decide) 1 0
          (by decide) (by decide)).inv := by
  letI := B.partialTotalStageImageInclusion_isIso 1 1 (le_refl 1)
  simp only [partialTotalFiveTermLast, partialTotalH1QuotientIso, Iso.trans_inv,
    cokernel.mapIso, cokernel.map, Category.assoc, cokernel.π_desc_assoc,
    Iso.hom_inv_id_assoc]

instance partialTotalFiveTermLast_epi : Epi (partialTotalFiveTermLast B) := by
  unfold partialTotalFiveTermLast
  infer_instance

private lemma first_zero : partialTotalFiveTermFirst B ≫ d₂ = 0 := by
  simp only [partialTotalFiveTermFirst,
    CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion,
    Category.assoc, kernel.condition, comp_zero]

private lemma second_zero : d₂ ≫ partialTotalFiveTermThird B = 0 := by
  rw [partialTotalFiveTermThird, ← Category.assoc, cokernel.condition, zero_comp]

private lemma third_zero : partialTotalFiveTermThird B ≫ partialTotalFiveTermLast B = 0 := by
  simp only [partialTotalFiveTermThird, partialTotalFiveTermLast,
    d2CokernelToAbutment, Category.assoc]
  rw [← Category.assoc (image.ι _), cokernel.condition, zero_comp, comp_zero, comp_zero]

private lemma exact_first :
    (ShortComplex.mk (partialTotalFiveTermFirst B) d₂ (first_zero B)).Exact := by
  let a := B.partialTotalH2LastColumnProjection ≫
    (CategoryTheory.SpectralSequence.firstQuadrantD2KernelIso S).hom
  let T := ShortComplex.mk (kernel.ι d₂) d₂ (kernel.condition d₂)
  let F : ShortComplex.mk (partialTotalFiveTermFirst B) d₂ (first_zero B) ⟶ T := {
    τ₁ := a
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by
      simp only [partialTotalFiveTermFirst,
        CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion,
        a, Category.comp_id, Category.assoc]
    comm₂₃ := by simp only [Category.comp_id, Category.id_comp] }
  letI : Epi F.τ₁ := by change Epi a; dsimp only [a]; infer_instance
  letI : IsIso F.τ₂ := inferInstance
  letI : Mono F.τ₃ := inferInstance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono F).2 (ShortComplex.exact_kernel d₂)

private lemma exact_second :
    (ShortComplex.mk d₂ (partialTotalFiveTermThird B) (second_zero B)).Exact := by
  let T := ShortComplex.mk d₂ (cokernel.π d₂) (cokernel.condition d₂)
  let F : T ⟶ ShortComplex.mk d₂ (partialTotalFiveTermThird B) (second_zero B) := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := d2CokernelToAbutment B
    comm₁₂ := by simp only [Category.comp_id, Category.id_comp]
    comm₂₃ := by simp only [partialTotalFiveTermThird, Category.id_comp] }
  letI : Epi F.τ₁ := inferInstance
  letI : IsIso F.τ₂ := inferInstance
  letI : Mono F.τ₃ := inferInstance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono F).1 (ShortComplex.exact_cokernel d₂)

private lemma exact_third :
    (ShortComplex.mk (partialTotalFiveTermThird B) (partialTotalFiveTermLast B)
      (third_zero B)).Exact := by
  let i := image.ι (X.stableIntervalStepToAbutment (-1) (0 : EInt))
  let T := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let a := CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection S ≫
    B.partialTotalH1FirstColumnIso.hom
  let F : ShortComplex.mk (partialTotalFiveTermThird B) (partialTotalFiveTermLast B)
      (third_zero B) ⟶ T := {
    τ₁ := a
    τ₂ := 𝟙 _
    τ₃ := B.partialTotalH1QuotientIso.hom
    comm₁₂ := by
      simp only [a, partialTotalFiveTermThird, d2CokernelToAbutment,
        CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection,
        Category.comp_id, Category.assoc]
    comm₂₃ := by
      simp only [partialTotalFiveTermLast, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  letI : Epi F.τ₁ := by change Epi a; dsimp only [a]; infer_instance
  letI : IsIso F.τ₂ := inferInstance
  letI : Mono F.τ₃ := inferInstance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono F).2 (ShortComplex.exact_cokernel i)

/-- The four maps extracted from this partial-total spectral sequence. -/
def partialTotalFiveTerm : ComposableArrows C 4 :=
  mk₄ (partialTotalFiveTermFirst B) d₂ (partialTotalFiveTermThird B)
    (partialTotalFiveTermLast B)

/-- Exactness follows from the page-three kernel and cokernel and the
two successive degree-one filtration images. -/
theorem partialTotalFiveTerm_exact : (partialTotalFiveTerm B).Exact where
  zero i hi := by
    cases i with
    | zero => exact first_zero B
    | succ i =>
      cases i with
      | zero => exact second_zero B
      | succ i =>
        cases i with
        | zero => exact third_zero B
        | succ i => omega
  exact i hi := by
    cases i with
    | zero => exact exact_first B
    | succ i =>
      cases i with
      | zero => exact exact_second B
      | succ i =>
        cases i with
        | zero => exact exact_third B
        | succ i => omega

end HomologicalComplex₂
