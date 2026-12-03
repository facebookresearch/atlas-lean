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

public import MathlibExt.Algebra.Homology.PartialTotalCoreInterval
public import MathlibExt.Algebra.Homology.PartialTotalConnectingDifferential
public import Mathlib.Tactic.FinCases

/-!
# Adjacent first-page intervals of a partial-total filtration

Let `B` be a first-quadrant bicomplex in an abelian category. Consecutive intervals of the
increasing first-page filtration have upper stages `m` and `m+1`, giving a composable pair of
cochain filtration maps.

The interval-to-step isomorphisms identify this pair with the corresponding partial-total step
map and adjacent upper-stage map. All source, middle, and target coordinates are included in
the diagram isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The map of consecutive first-page upper filtration stages.

Map the complete cochain filtration upper endpoint selected at `(m,q)` to the upper endpoint
selected at `(m+1,q)`. -/
noncomputable def partialTotalE₁CoreSuccessorMap (m q : ℕ) :
    B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) ⟶
      B.partialTotalCochainFiltration.obj ((core).i₂ (m + 1, q)) :=
  B.partialTotalCochainFiltration.map
    (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
      change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
      simp))

/-- The adjacent upper-stage map in partial-total step coordinates.

Transport the successor filtration map through the middle components of the two interval-to-
step isomorphisms. -/
noncomputable def partialTotalE₁AdjacentCochainMap (m q : ℕ) :
    (B.partialTotalStepCochainShortComplex m).X₂ ⟶
      (B.partialTotalStepCochainShortComplex (m + 1)).X₂ :=
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  (e₀.app 1).inv ≫ B.partialTotalE₁CoreSuccessorMap m q ≫
    (e₁.app 1).hom

/-- The composable diagram of adjacent first-page core intervals.

Use the lower-to-upper map for column `m` followed by the upper-stage successor map. -/
noncomputable def partialTotalE₁AdjacentCoreDiagram (m q : ℕ) :
    ComposableArrows (CochainComplex C ℤ) 2 :=
  ComposableArrows.mk₂
    (B.partialTotalCochainFiltration.map
      (homOfLE ((core).le₁₂ (m, q))))
    (B.partialTotalE₁CoreSuccessorMap m q)

/-- The adjacent filtration diagram in partial-total step coordinates.

Use the step short-complex inclusion followed by the transported adjacent cochain map. -/
noncomputable def partialTotalE₁AdjacentStepDiagram (m q : ℕ) :
    ComposableArrows (CochainComplex C ℤ) 2 :=
  ComposableArrows.mk₂
    (B.partialTotalStepCochainShortComplex m).f
    (B.partialTotalE₁AdjacentCochainMap m q)

/-- The coordinate isomorphism of adjacent core and step diagrams.

The two interval-to-step comparisons identify the adjacent first-page composable diagram with
its partial-total step presentation. -/
noncomputable def partialTotalE₁AdjacentDiagramIso (m q : ℕ) :
    B.partialTotalE₁AdjacentCoreDiagram m q ≅
      B.partialTotalE₁AdjacentStepDiagram m q := by
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  refine ComposableArrows.isoMk₂
    (e₀.app 0) (e₀.app 1) (e₁.app 1) ?_ ?_
  · exact ComposableArrows.naturality' e₀.hom 0 1
  · dsimp [partialTotalE₁AdjacentCoreDiagram,
      partialTotalE₁AdjacentStepDiagram,
      partialTotalE₁AdjacentCochainMap]
    change
      B.partialTotalE₁CoreSuccessorMap m q ≫ (e₁.app 1).hom =
        (e₀.app 1).hom ≫ (e₀.app 1).inv ≫
          B.partialTotalE₁CoreSuccessorMap m q ≫ (e₁.app 1).hom
    rw [Iso.hom_inv_id_assoc]

/-- The lower stage of step `m+1` is isomorphic to the upper stage of step `m`. -/
def partialTotalAdjacentStepChainIso (m : ℕ) :
    (B.partialTotalStepShortComplex (m + 1)).X₁ ≅
      (B.partialTotalStepShortComplex m).X₂ :=
  eqToIso (B.partialTotalStepShortComplex_X₁_succ m) ≪≫
    (eqToIso (B.partialTotalStepShortComplex_X₂ m)).symm

/-- The canonical chain middle index is the lower index of the next core interval. -/
theorem partialTotalE₁MiddleIndex (m q : ℕ) :
    (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
  simp only [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Compatibility of the upper interval coordinate with the uniform-step coordinate. -/
theorem partialTotalE₁StepIso_upper_stage (p q : ℕ) :
    (B.partialTotalE₁StepIso p q).app 1 ≪≫
        eqToIso (B.partialTotalStepShortComplex_X₂ p) =
      B.partialTotalE₁UpperIso p q := by
  cases p with
  | zero =>
      change B.partialTotalE₁UpperIso 0 q ≪≫ Iso.refl _ = _
      simp only [Iso.trans_refl]
  | succ p =>
      change B.partialTotalE₁UpperIso (p + 1) q ≪≫ Iso.refl _ = _
      simp only [Iso.trans_refl]

/-- Compatibility of the successor lower interval coordinate with the uniform-step coordinate. -/
theorem partialTotalE₁StepIso_lower_stage (m q : ℕ) :
    (B.partialTotalE₁StepIso (m + 1) q).app 0 ≪≫
        eqToIso (B.partialTotalStepShortComplex_X₁_succ m) =
      B.partialTotalE₁LowerSuccIso m q := by
  change B.partialTotalE₁LowerSuccIso m q ≪≫ Iso.refl _ = _
  simp only [Iso.trans_refl]

/-- The successor lower chart and preceding upper chart agree after
transport of their common endpoint. -/
@[reassoc]
theorem partialTotalE₁LowerSuccIso_index_upper (m q : ℕ) :
    (eqToIso (congrArg B.partialTotalEIntFiltration.obj
        (partialTotalE₁MiddleIndex m q))).hom ≫
        (B.partialTotalE₁LowerSuccIso m q).hom =
      (B.partialTotalE₁UpperIso m q).hom := by
  dsimp only [partialTotalE₁LowerSuccIso, partialTotalE₁UpperIso]
  simp only [Iso.trans_hom, CategoryTheory.eqToIso.hom]
  rw [← Category.assoc, CategoryTheory.eqToHom_trans]

/-- Compatibility of the chain interval charts with adjacent filtration stages. -/
@[reassoc]
theorem partialTotalE₁ChainMiddleChart (m q : ℕ) :
    (eqToIso (congrArg B.partialTotalEIntFiltration.obj
        (partialTotalE₁MiddleIndex m q))).hom ≫
        ((B.partialTotalE₁StepIso (m + 1) q).app 0).hom ≫
        (B.partialTotalAdjacentStepChainIso m).hom =
      ((B.partialTotalE₁StepIso m q).app 1).hom := by
  apply (cancel_mono (eqToIso (B.partialTotalStepShortComplex_X₂ m)).hom).1
  have h₁ := congrArg Iso.hom (B.partialTotalE₁StepIso_lower_stage m q)
  have h₀ := congrArg Iso.hom (B.partialTotalE₁StepIso_upper_stage m q)
  simp only [Iso.trans_hom] at h₁ h₀
  simp only [partialTotalAdjacentStepChainIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₁, h₀]
  exact B.partialTotalE₁LowerSuccIso_index_upper m q

/-- Each cochain interval coordinate is the extension of its chain interval coordinate. -/
theorem partialTotalE₁CochainStepIso_app (p q : ℕ) (i : Fin 2) :
    HEq ((B.partialTotalE₁CochainStepIso p q).app i)
      ((ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app i)) := by
  fin_cases i
  · apply heq_of_eq
    apply Iso.ext
    change (𝟙 _ ≫ (ComplexShape.embeddingDownNat.extendFunctor C).map
      ((B.partialTotalE₁StepIso p q).hom.app 0) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id, Functor.mapIso_hom, Iso.app_hom]
    rfl
  · apply heq_of_eq
    apply Iso.ext
    change (𝟙 _ ≫ (ComplexShape.embeddingDownNat.extendFunctor C).map
      ((B.partialTotalE₁StepIso p q).hom.app 1) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id, Functor.mapIso_hom, Iso.app_hom]
    rfl

/-- The lower cochain interval coordinate is the extension of the lower chain coordinate. -/
theorem partialTotalE₁CochainStepIso_app_zero (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 0 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 0) :=
  eq_of_heq (B.partialTotalE₁CochainStepIso_app p q 0)

/-- The upper cochain interval coordinate is the extension of the upper chain coordinate. -/
theorem partialTotalE₁CochainStepIso_app_one (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 1 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 1) :=
  eq_of_heq (B.partialTotalE₁CochainStepIso_app p q 1)

/-- The adjacent cochain-stage isomorphism is the extension of the chain-stage isomorphism. -/
theorem partialTotalAdjacentStepCochainIso_eq_mapChain (m : ℕ) :
    B.partialTotalAdjacentStepCochainIso m =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        (B.partialTotalAdjacentStepChainIso m) := by
  dsimp only [partialTotalAdjacentStepCochainIso, partialTotalAdjacentStepChainIso]
  congr 1
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
    CategoryTheory.eqToIso.inv,
    CategoryTheory.eqToHom_trans]

/-- Cochain extension preserves the common-endpoint coordinate equation. -/
@[reassoc]
theorem partialTotalE₁CochainMiddleChart (m q : ℕ) :
    (eqToIso (congrArg B.partialTotalCochainFiltration.obj
        (partialTotalE₁MiddleIndex m q))).hom ≫
        ((B.partialTotalE₁CochainStepIso (m + 1) q).app 0).hom ≫
        (B.partialTotalAdjacentStepCochainIso m).hom =
      ((B.partialTotalE₁CochainStepIso m q).app 1).hom := by
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  have h := congrArg E.map (B.partialTotalE₁ChainMiddleChart m q)
  simp only [Functor.map_comp, CategoryTheory.eqToIso.hom] at h
  rw [B.partialTotalE₁CochainStepIso_app_zero, B.partialTotalE₁CochainStepIso_app_one,
    B.partialTotalAdjacentStepCochainIso_eq_mapChain]
  dsimp only [partialTotalCochainFiltration, partialTotalStepCochainShortComplex,
    ShortComplex.map, Functor.comp_obj]
  simp only [Functor.mapIso_hom]
  have htransport :
      (eqToIso (congrArg (fun i => E.obj (B.partialTotalEIntFiltration.obj i))
        (partialTotalE₁MiddleIndex m q))).hom =
      E.map (eqToHom (congrArg B.partialTotalEIntFiltration.obj
        (partialTotalE₁MiddleIndex m q))) := by
    change eqToHom (congrArg (fun i => E.obj (B.partialTotalEIntFiltration.obj i))
        (partialTotalE₁MiddleIndex m q)) =
      E.map (eqToHom (congrArg B.partialTotalEIntFiltration.obj
        (partialTotalE₁MiddleIndex m q)))
    exact (CategoryTheory.eqToHom_map E
      (congrArg B.partialTotalEIntFiltration.obj
        (partialTotalE₁MiddleIndex m q))).symm
  rw [htransport]
  exact h

/-- Interval-to-cone homology coordinates as a natural isomorphism. -/
def partialTotalSpectralObjectHNatIso (n : ℤ) :
    B.partialTotalSpectralObject.H n ≅
      B.partialTotalCochainFiltration.mapComposableArrows 1 ⋙
        HomotopyCategory.composableArrowsFunctor C ⋙
          HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n := by
  change (B.partialTotalCochainFiltration.mapComposableArrows 1 ⋙
      HomotopyCategory.composableArrowsFunctor C) ⋙
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n) ≅ _
  exact Functor.isoWhiskerLeft _
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n)

/-- The interval component of the interval-to-cone homology isomorphism. -/
@[simp]
theorem partialTotalSpectralObjectHNatIso_app (n : ℤ) {i j : EInt} (h : i ≤ j) :
    (B.partialTotalSpectralObjectHNatIso n).app (ComposableArrows.mk₁ (homOfLE h)) =
      B.partialTotalSpectralObjectHObjIso n h := rfl

end HomologicalComplex₂

end
