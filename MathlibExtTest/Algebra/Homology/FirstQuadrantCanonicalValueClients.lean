/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltration
import MathlibExt.Algebra.Homology.PartialTotalConnectingDifferential
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Canonical first-quadrant filtration coordinates and signed connecting maps

Raw cell inclusions in a two-column rational bicomplex test retained-cell retractions,
general degreewise isomorphisms, finite-antidiagonal coordinates and the filtered-object
functor on a nonidentity map. An independently formed cone cycle with coordinates (-1,1)
computes the actual completed spectral connecting map with positive coefficient one,
and actual bicomplex doubling gives coefficient two.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.HomComplex
open scoped ZeroObject

namespace FirstQuadrantCanonicalValueClients.Connecting

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev cells : ℕ → C
  | 0 => Q
  | _ + 1 => 0
private abbrev row : ChainComplex C ℕ :=
  ChainComplex.of cells (fun _ => 0) (by intro n; simp)
private abbrev rows : ℕ → ChainComplex C ℕ
  | 0 => row
  | 1 => row
  | _ + 2 => 0
private def horizontal : ∀ n : ℕ, rows (n + 1) ⟶ rows n
  | 0 => 𝟙 row
  | _ + 1 => 0
private abbrev B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of rows horizontal (by
    intro n
    cases n <;> exact zero_comp)

private def double : B ⟶ B := (2 : ℕ) • 𝟙 B
private def doubleQ : Q ⟶ Q := (2 : ℕ) • 𝟙 Q
private abbrev total := B.total (ComplexShape.down ℕ)
private lemma total_zero :
    (ComplexShape.down ℕ).π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (0, 0) = 0 := rfl
private lemma total_one :
    (ComplexShape.down ℕ).π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (1, 0) = 1 := rfl
private def upperCell : Q ⟶ total.X 1 := B.ιTotal (ComplexShape.down ℕ) 1 0 1 total_one
private def lowerCell : Q ⟶ total.X 0 := B.ιTotal (ComplexShape.down ℕ) 0 0 0 total_zero

private def lowerChain : Q ⟶ (B.partialTotal 0).X 0 :=
  B.partialTotalComponent 0 (0 : Fin 1) 0 0 rfl
private def upperChain : Q ⟶ (B.partialTotal 1).X 1 :=
  B.partialTotalComponent 1 (1 : Fin 2) 0 1 rfl

private theorem lowerChain_total : lowerChain ≫ (B.partialTotalι 0).f 0 = lowerCell :=
  B.partialTotalComponent_comp_partialTotalι 0 (0 : Fin 1) 0 0 rfl
private theorem upperChain_total : upperChain ≫ (B.partialTotalι 1).f 1 = upperCell :=
  B.partialTotalComponent_comp_partialTotalι 1 (1 : Fin 2) 0 1 rfl

private theorem upperCell_d : upperCell ≫ total.d 1 0 = lowerCell := by
  have hhorizontal : (ChainComplex.of.d rows horizontal 1 0).f 0 = 𝟙 Q := by
    have h : ChainComplex.of.d rows horizontal (0 + 1) 0 = 𝟙 row := by
      rw [ChainComplex.of_d]
      rfl
    exact HomologicalComplex.congr_hom h 0
  change B.ιTotal (ComplexShape.down ℕ) 1 0 1 total_one ≫
    (B.D₁ (ComplexShape.down ℕ) 1 0 + B.D₂ (ComplexShape.down ℕ) 1 0) = _
  rw [Preadditive.comp_add]
  rw [B.ι_D₁, B.ι_D₂]
  rw [B.d₁_eq' (ComplexShape.down ℕ) (by decide : (ComplexShape.down ℕ).Rel 1 0) 0 0,
    B.d₂_eq_zero (ComplexShape.down ℕ) 1 0 0 (by decide)]
  simp [horizontal, ChainComplex.of_d, lowerCell, B.ιTotalOrZero_eq, hhorizontal,
    Category.id_comp]

private theorem upperChain_d :
    upperChain ≫ (B.partialTotal 1).d 1 0 =
      lowerChain ≫ (B.partialTotalMap (by decide : 0 ≤ 1)).f 0 := by
  apply (cancel_mono ((B.partialTotalι 1).f 0)).mp
  rw [Category.assoc, ← (B.partialTotalι 1).comm, ← Category.assoc, upperChain_total,
    upperCell_d]
  rw [Category.assoc]
  have h := HomologicalComplex.congr_hom
    (B.partialTotalMap_comp_partialTotalι (by decide : 0 ≤ 1)) 0
  simp only [HomologicalComplex.comp_f] at h
  rw [h, lowerChain_total]

private lemma embedding_zero : ComplexShape.embeddingDownNat.f 0 = (0 : ℤ) := by
  change -(0 : ℤ) = 0
  rfl
private lemma embedding_one : ComplexShape.embeddingDownNat.f 1 = (-1 : ℤ) := by
  change -(1 : ℤ) = -1
  rfl
private lemma next_neg_one : (ComplexShape.up ℤ).next (-1) = 0 := by
  rw [CochainComplex.next]
  rfl
private lemma next_zero : (ComplexShape.up ℤ).next 0 = 1 := by
  rw [CochainComplex.next]
  rfl

private abbrev S := B.partialTotalStepCochainShortComplex 1
private abbrev hS : S.ShortExact := B.partialTotalStepCochainShortExact 1
private def lowerChart : S.X₁.X 0 ≅ (B.partialTotal 0).X 0 :=
  (B.partialTotal 0).extendXIso ComplexShape.embeddingDownNat embedding_zero
private def upperChart : S.X₂.X (-1) ≅ (B.partialTotal 1).X 1 :=
  (B.partialTotal 1).extendXIso ComplexShape.embeddingDownNat embedding_one
private def lowerLift : Q ⟶ S.X₁.X 0 :=
  lowerChain ≫ lowerChart.inv
private def upperLift : Q ⟶ S.X₂.X (-1) :=
  upperChain ≫ upperChart.inv

private theorem lifted_boundary : lowerLift ≫ S.f.f 0 = upperLift ≫ S.X₂.d (-1) 0 := by
  change (lowerChain ≫ ((B.partialTotal 0).extendXIso ComplexShape.embeddingDownNat
    (i := 0) (i' := 0) embedding_zero).inv) ≫
      (HomologicalComplex.extendMap (B.partialTotalMap (by decide : 0 ≤ 1))
        ComplexShape.embeddingDownNat).f 0 =
    (upperChain ≫ ((B.partialTotal 1).extendXIso ComplexShape.embeddingDownNat
      (i := 1) (i' := -1) embedding_one).inv) ≫
        ((B.partialTotal 1).extend ComplexShape.embeddingDownNat).d (-1) 0
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat embedding_zero,
    HomologicalComplex.extend_d_eq _ ComplexShape.embeddingDownNat embedding_one embedding_zero]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun f => f ≫
      ((B.partialTotal 1).extendXIso ComplexShape.embeddingDownNat
        (i := 0) (i' := 0) embedding_zero).inv) upperChain_d.symm

private theorem lowerLift_closed : lowerLift ≫ S.X₁.d 0 1 = 0 := by
  have hz : IsZero (S.X₁.X 1) := by
    apply (B.partialTotal 0).isZero_extend_X ComplexShape.embeddingDownNat
    intro n hn
    change -(n : ℤ) = 1 at hn
    omega
  exact hz.eq_of_tgt _ _

private def upperRow : Q ⟶ S.X₃.X (-1) := upperLift ≫ S.g.f (-1)
private theorem upperRow_closed : upperRow ≫ S.X₃.d (-1) 0 = 0 := by
  rw [upperRow, Category.assoc, S.g.comm, ← Category.assoc, ← lifted_boundary,
    Category.assoc]
  have h := HomologicalComplex.congr_hom S.zero 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h
  rw [h, comp_zero]

private def rowClass : Q ⟶ S.X₃.homology (-1) :=
  S.X₃.liftCycles upperRow 0 next_neg_one upperRow_closed ≫ S.X₃.homologyπ (-1)
private def lowerClass : Q ⟶ S.X₁.homology 0 :=
  S.X₁.liftCycles lowerLift 1 next_zero lowerLift_closed ≫ S.X₁.homologyπ 0

private theorem step_boundary : rowClass ≫ hS.δ (-1) 0 (by decide) = lowerClass := by
  simpa only [rowClass, lowerClass, Category.assoc] using
    hS.δ_eq (-1) 0 (by decide) upperRow upperRow_closed
      upperLift rfl lowerLift lifted_boundary 1 next_zero

private def totalRecover : total.X 0 ⟶ Q := B.totalDesc (fun i j h => by
  change i + j = 0 at h
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i
  subst j
  exact 𝟙 Q)
private theorem lowerCell_recover : lowerCell ≫ totalRecover = 𝟙 Q :=
  B.ι_totalDesc _ 0 0 rfl

private def lowerRecover : S.X₁.X 0 ⟶ Q :=
  lowerChart.hom ≫ (B.partialTotalι 0).f 0 ≫ totalRecover
private theorem lowerLift_recover : lowerLift ≫ lowerRecover = 𝟙 Q := by
  rw [lowerLift, lowerRecover]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, lowerChain_total, lowerCell_recover]

private theorem lowerIncoming_zero : S.X₁.d (-1) 0 = 0 := by
  have h0 := B.partialTotalZeroShortExact
  have hi : IsIso B.partialTotalZeroShortComplex.g :=
    (h0.isIso_g_iff).mpr (isZero_zero _)
  let e : (B.partialTotal 0).X 1 ≅ (B.totalRow 0).X 1 :=
    (HomologicalComplex.eval C (ComplexShape.down ℕ) 1).mapIso
      (asIso B.partialTotalZeroShortComplex.g)
  have hz : IsZero ((B.partialTotal 0).X 1) :=
    IsZero.of_iso (isZero_zero C) (e ≪≫ B.totalRowXIso 0 1 1 rfl)
  have hx : IsZero (S.X₁.X (-1)) := IsZero.of_iso hz
    ((B.partialTotal 0).extendXIso ComplexShape.embeddingDownNat
      (i := 1) (i' := -1) embedding_one)
  exact hx.eq_of_src _ _

private def lowerHomologyRecover : S.X₁.homology 0 ⟶ Q :=
  (S.X₁.isoHomologyπ (-1) 0 (by simp only [CochainComplex.prev]; rfl) lowerIncoming_zero).inv ≫
    S.X₁.iCycles 0 ≫ lowerRecover
private theorem lowerClass_recover : lowerClass ≫ lowerHomologyRecover = 𝟙 Q := by
  rw [lowerClass, lowerHomologyRecover]
  simp only [Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    Category.id_comp, HomologicalComplex.liftCycles_i_assoc]
  exact lowerLift_recover

private abbrev cone := CochainComplex.mappingCone S.f
private def coneInput : Q ⟶ cone.X (-1) :=
  -(lowerLift ≫ (CochainComplex.mappingCone.inl S.f).v 0 (-1) (by decide)) +
    upperLift ≫ (CochainComplex.mappingCone.inr S.f).f (-1)

private theorem coneInput_closed : coneInput ≫ cone.d (-1) 0 = 0 := by
  have hclosed : lowerLift ≫ S.X₁.d 0 1 ≫
      (CochainComplex.mappingCone.inl S.f).v 1 0 (by decide) = 0 := by
    rw [← Category.assoc, lowerLift_closed, zero_comp]
  have hboundary : lowerLift ≫ S.f.f 0 ≫
      (CochainComplex.mappingCone.inr S.f).f 0 =
      upperLift ≫ S.X₂.d (-1) 0 ≫ (CochainComplex.mappingCone.inr S.f).f 0 := by
    simpa only [Category.assoc] using
      congrArg (fun f => f ≫ (CochainComplex.mappingCone.inr S.f).f 0) lifted_boundary
  rw [coneInput, Preadditive.add_comp, Preadditive.neg_comp]
  simp only [Category.assoc]
  rw [CochainComplex.mappingCone.inl_v_d S.f 0 (-1) 1 (by decide) (by decide),
    CochainComplex.mappingCone.inr_f_d S.f (-1) 0]
  simp only [Preadditive.comp_sub, Category.assoc]
  rw [hclosed, sub_zero, hboundary, neg_add_cancel]

private def coneClass : Q ⟶ cone.homology (-1) :=
  cone.liftCycles coneInput 0 next_neg_one coneInput_closed ≫ cone.homologyπ (-1)

private theorem coneInput_desc :
    coneInput ≫ (CochainComplex.mappingCone.descShortComplex S).f (-1) = upperRow := by
  simp only [coneInput, upperRow, Preadditive.add_comp, Preadditive.neg_comp,
    Category.assoc, CochainComplex.mappingCone.descShortComplex,
    CochainComplex.mappingCone.inl_v_desc_f,
    CochainComplex.mappingCone.inr_f_desc_f, Cochain.zero_v,
    comp_zero, neg_zero, zero_add]

private theorem coneClass_desc :
    coneClass ≫ HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.descShortComplex S) (-1) = rowClass := by
  have hcycles : cone.liftCycles coneInput 0 next_neg_one coneInput_closed ≫
      HomologicalComplex.cyclesMap (CochainComplex.mappingCone.descShortComplex S) (-1) =
      S.X₃.liftCycles upperRow 0 next_neg_one upperRow_closed := by
    apply (cancel_mono (S.X₃.iCycles (-1))).mp
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i]
    exact coneInput_desc
  calc
    _ = (cone.liftCycles coneInput 0 next_neg_one coneInput_closed ≫
        HomologicalComplex.cyclesMap (CochainComplex.mappingCone.descShortComplex S) (-1)) ≫
        S.X₃.homologyπ (-1) := by
      simp only [coneClass, Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = rowClass := congrArg (fun f => f ≫ S.X₃.homologyπ (-1)) hcycles

private abbrev F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
private def homologyChart (n : ℤ) (K : CochainComplex C ℤ) :
    (F.shift n).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≅
      K.homology n :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app K
private def triangleInput : Q ⟶ (F.shift (-1)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone) :=
  coneClass ≫ (homologyChart (-1) cone).inv
private def triangleRecover : (F.shift (0 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj S.X₁) ⟶ Q :=
  (homologyChart 0 S.X₁).hom ≫ lowerHomologyRecover

private theorem triangle_boundary_value : triangleInput ≫
    F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide) ≫
      triangleRecover = 𝟙 Q := by
  have hδ : F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f)
      (-1) 0 (by decide) = (homologyChart (-1) cone).hom ≫
        HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) (-1) ≫
        hS.δ (-1) 0 (by decide) ≫ (homologyChart 0 S.X₁).inv :=
    CochainComplex.mappingCone.homologySequenceδ_triangleh (S := S) hS (-1) 0 (by decide)
  calc
    _ = (coneClass ≫ HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex S) (-1)) ≫
        hS.δ (-1) 0 (by decide) ≫ lowerHomologyRecover := by
      simp only [triangleInput, triangleRecover, hδ, Category.assoc,
        Iso.inv_hom_id_assoc]
    _ = rowClass ≫ hS.δ (-1) 0 (by decide) ≫ lowerHomologyRecover := by rw [coneClass_desc]
    _ = lowerClass ≫ lowerHomologyRecover := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ lowerHomologyRecover) step_boundary
    _ = 𝟙 Q := lowerClass_recover

private theorem coneInput_signed_projection : coneInput ≫
    (CochainComplex.mappingCone.triangle S.f).mor₃.f (-1) ≫
      (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by decide)).hom = lowerLift := by
  have hleft : (CochainComplex.mappingCone.inl S.f).v 0 (-1) (by decide) ≫
      (CochainComplex.mappingCone.triangle S.f).mor₃.f (-1) ≫
        (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by decide)).hom = -𝟙 (S.X₁.X 0) := by
    rw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f_assoc]
    simp only [Preadditive.neg_comp, Iso.inv_hom_id]
  have hright : (CochainComplex.mappingCone.inr S.f).f (-1) ≫
      (CochainComplex.mappingCone.triangle S.f).mor₃.f (-1) ≫
        (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by decide)).hom = 0 := by
    rw [CochainComplex.mappingCone.inr_f_triangle_mor₃_f_assoc, zero_comp]
  simp only [coneInput, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    hleft, hright, Preadditive.comp_neg, Category.comp_id, neg_neg, comp_zero, add_zero]

example : coneInput ≫ (CochainComplex.mappingCone.triangle S.f).mor₃.f (-1) ≫
    (S.X₁.shiftFunctorObjXIso 1 (-1) 0 (by decide)).hom ≠ 0 := by
  rw [coneInput_signed_projection]
  intro h
  have he := lowerLift_recover
  rw [h, zero_comp] at he
  have hv := ConcreteCategory.congr_hom he (1 : ℚ)
  exact (by decide : (0 : ℚ) ≠ 1) hv

example : triangleInput ≫
    F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide) ≫
      triangleRecover = 𝟙 Q := triangle_boundary_value

example : triangleInput ≫
    F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide) ≫
      triangleRecover ≠ 0 := by
  rw [triangle_boundary_value]
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℚ)
  exact (by decide : (1 : ℚ) ≠ 0) hv

private def zeroStep : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (0 : (0 : CochainComplex C ℤ) ⟶ S.X₁) (𝟙 S.X₁) (by exact Category.comp_id _)
private theorem zeroStep_exact : zeroStep.ShortExact := by
  letI instMonoZeroStepG : Mono zeroStep.g := by
    change Mono (𝟙 S.X₁)
    infer_instance
  letI instMonoZeroStepF : Mono zeroStep.f := by
    change Mono (0 : (0 : CochainComplex C ℤ) ⟶ S.X₁)
    infer_instance
  letI instEpiZeroStepG : Epi zeroStep.g := by
    change Epi (𝟙 S.X₁)
    infer_instance
  exact ShortComplex.ShortExact.mk' ((zeroStep.exact_iff_mono rfl).mpr inferInstance)
    inferInstance inferInstance

private abbrev compositionTriangle := CochainComplex.mappingConeCompTriangle zeroStep.f S.f
private def triangleDelta : (F.shift (-1 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj S.X₁) :=
  F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide)
private def compositionDelta : (F.shift (-1 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone zeroStep.f)) :=
  F.homologySequenceδ
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj compositionTriangle)
    (-1) 0 (by decide)
private def zeroStepInr : S.X₁ ⟶ CochainComplex.mappingCone zeroStep.f :=
  CochainComplex.mappingCone.inr zeroStep.f
private def zeroStepDesc : CochainComplex.mappingCone zeroStep.f ⟶ S.X₁ :=
  CochainComplex.mappingCone.descShortComplex zeroStep
private def mappedZeroStepInr : (F.shift (0 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj S.X₁) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone zeroStep.f)) :=
  (F.shift (0 : ℤ)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map zeroStepInr)
private def mappedZeroStepDesc : (F.shift (0 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone zeroStep.f)) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj S.X₁) :=
  (F.shift (0 : ℤ)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map zeroStepDesc)
private def triangleToComposition :
    CochainComplex.mappingCone.triangle S.f ⟶ compositionTriangle where
  hom₁ := CochainComplex.mappingCone.inr zeroStep.f
  hom₂ := CochainComplex.mappingCone.inr (zeroStep.f ≫ S.f)
  hom₃ := 𝟙 cone
  comm₁ := by
    change S.f ≫ CochainComplex.mappingCone.inr (zeroStep.f ≫ S.f) =
      CochainComplex.mappingCone.inr zeroStep.f ≫
        CochainComplex.mappingCone.map zeroStep.f (zeroStep.f ≫ S.f)
          (𝟙 _) S.f (Category.id_comp (zeroStep.f ≫ S.f)).symm
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [HomologicalComplex.comp_f, CochainComplex.mappingCone.map,
      CochainComplex.mappingCone.inr_f_desc_f]
    rfl
  comm₂ := by
    change CochainComplex.mappingCone.inr S.f ≫ 𝟙 cone =
      CochainComplex.mappingCone.inr (zeroStep.f ≫ S.f) ≫
        CochainComplex.mappingCone.map (zeroStep.f ≫ S.f) S.f
          zeroStep.f (𝟙 _) (Category.comp_id (zeroStep.f ≫ S.f))
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_f_desc_f,
      Category.id_comp, Category.comp_id]
  comm₃ := by
    change (CochainComplex.mappingCone.triangle S.f).mor₃ ≫
        (CochainComplex.mappingCone.inr zeroStep.f)⟦1⟧' =
      𝟙 cone ≫ (CochainComplex.mappingCone.triangle S.f).mor₃ ≫
        (CochainComplex.mappingCone.inr zeroStep.f)⟦1⟧'
    simp only [Category.id_comp]

private def compositionRecover : (F.shift (0 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone zeroStep.f)) ⟶ Q :=
  (F.shift (0 : ℤ)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
    (CochainComplex.mappingCone.descShortComplex zeroStep)) ≫ triangleRecover

private theorem composition_boundary_value : triangleInput ≫
    F.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj compositionTriangle)
      (-1) 0 (by decide) ≫ compositionRecover = 𝟙 Q := by
  let QF := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hn : (F.shift (-1 : ℤ)).map (QF.map (𝟙 cone)) ≫ compositionDelta =
      triangleDelta ≫ mappedZeroStepInr :=
    F.homologySequenceδ_naturality (QF.mapTriangle.map triangleToComposition)
      (-1) 0 (by decide)
  have hid : (F.shift (-1 : ℤ)).map (QF.map (𝟙 cone)) =
      𝟙 ((F.shift (-1 : ℤ)).obj (QF.obj cone)) := by
    calc
      _ = (F.shift (-1 : ℤ)).map (𝟙 (QF.obj cone)) :=
        congrArg ((F.shift (-1 : ℤ)).map) (QF.map_id cone)
      _ = _ := (F.shift (-1 : ℤ)).map_id (QF.obj cone)
  have hδ : compositionDelta = triangleDelta ≫ mappedZeroStepInr := by
    calc
      _ = 𝟙 _ ≫ compositionDelta := (Category.id_comp compositionDelta).symm
      _ = (F.shift (-1 : ℤ)).map (QF.map (𝟙 cone)) ≫ compositionDelta :=
        congrArg (fun f => f ≫ compositionDelta) hid.symm
      _ = _ := hn
  have hdesc : zeroStepInr ≫ zeroStepDesc = 𝟙 S.X₁ := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (CochainComplex.mappingCone.inr zeroStep.f).f n ≫
      (CochainComplex.mappingCone.descShortComplex zeroStep).f n = 𝟙 (S.X₁.X n)
    dsimp only [zeroStep, CochainComplex.mappingCone.descShortComplex]
    exact CochainComplex.mappingCone.inr_f_desc_f _ _ _ _ n
  have hQ : QF.map zeroStepInr ≫ QF.map zeroStepDesc = 𝟙 (QF.obj S.X₁) := by
    calc
      _ = QF.map (zeroStepInr ≫ zeroStepDesc) := (QF.map_comp _ _).symm
      _ = QF.map (𝟙 S.X₁) := congrArg QF.map hdesc
      _ = _ := QF.map_id S.X₁
  have hmap : mappedZeroStepInr ≫ mappedZeroStepDesc =
      𝟙 ((F.shift (0 : ℤ)).obj (QF.obj S.X₁)) := by
    calc
      _ = (F.shift (0 : ℤ)).map (QF.map zeroStepInr ≫ QF.map zeroStepDesc) :=
        ((F.shift (0 : ℤ)).map_comp _ _).symm
      _ = (F.shift (0 : ℤ)).map (𝟙 (QF.obj S.X₁)) :=
        congrArg ((F.shift (0 : ℤ)).map) hQ
      _ = _ := (F.shift (0 : ℤ)).map_id (QF.obj S.X₁)
  change triangleInput ≫ compositionDelta ≫ compositionRecover = 𝟙 Q
  have hrec : compositionRecover = mappedZeroStepDesc ≫ triangleRecover := rfl
  calc
    _ = triangleInput ≫ (triangleDelta ≫ mappedZeroStepInr) ≫
        (mappedZeroStepDesc ≫ triangleRecover) := by rw [hδ, hrec]
    _ = triangleInput ≫ triangleDelta ≫
        (mappedZeroStepInr ≫ mappedZeroStepDesc) ≫ triangleRecover := by
      simp only [Category.assoc]
    _ = triangleInput ≫ triangleDelta ≫ triangleRecover := by
      calc
        _ = triangleInput ≫ triangleDelta ≫
            𝟙 ((F.shift (0 : ℤ)).obj (QF.obj S.X₁)) ≫ triangleRecover :=
          congrArg (fun f => triangleInput ≫ triangleDelta ≫ f ≫ triangleRecover) hmap
        _ = _ := congrArg (fun f => triangleInput ≫ triangleDelta ≫ f)
          (Category.id_comp triangleRecover)
    _ = 𝟙 Q := triangle_boundary_value

example : triangleInput ≫
    F.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj compositionTriangle)
      (-1) 0 (by decide) ≫ compositionRecover = 𝟙 Q := composition_boundary_value

private abbrev completed := horizontalCompleteFiltrationCochainDiagram B
private def fIndex : ((-1 : ℤ) : EInt) ⟶ ((0 : ℤ) : EInt) := homOfLE (by decide)
private def gIndex : ((0 : ℤ) : EInt) ⟶ ((1 : ℤ) : EInt) := homOfLE (by decide)
private abbrev completedF := completed.map fIndex
private abbrev completedG := completed.map gIndex

private def stageZeroIso : completed.obj ((0 : ℤ) : EInt) ≅ S.X₁ :=
  (ComplexShape.embeddingDownNat.extendFunctor C).mapIso (B.partialTotalEIntFiltrationObjIso 0)
private def stageOneIso : completed.obj ((1 : ℤ) : EInt) ≅ S.X₂ :=
  (ComplexShape.embeddingDownNat.extendFunctor C).mapIso (B.partialTotalEIntFiltrationObjIso 1)
private def stageNegativeIso : completed.obj ((-1 : ℤ) : EInt) ≅ (0 : CochainComplex C ℤ) := by
  apply IsZero.isoZero
  have hz : IsZero (B.partialTotalEIntFiltration.obj ((-1 : ℤ) : EInt)) := by
    change IsZero (B.partialTotalFunctor.nonnegativeIntObj (-1))
    exact CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg
      B.partialTotalFunctor (-1) (by decide)
  exact (ComplexShape.embeddingDownNat.extendFunctor C).map_isZero hz

private theorem finiteStageMap : completedG ≫ stageOneIso.hom = stageZeroIso.hom ≫ S.f := by
  apply (cancel_epi stageZeroIso.inv).mp
  have h := congrArg
    (fun f => (ComplexShape.embeddingDownNat.extendFunctor C).map f)
    (B.partialTotalEIntFiltrationObjIso_inv_comp_map (by decide : 0 ≤ 1))
  have hmap : stageZeroIso.inv ≫ completedG ≫ stageOneIso.hom = S.f := by
    change (ComplexShape.embeddingDownNat.extendFunctor C).map
        (B.partialTotalEIntFiltrationObjIso 0).inv ≫
      (ComplexShape.embeddingDownNat.extendFunctor C).map
        (B.partialTotalEIntFiltration.map gIndex) ≫
      (ComplexShape.embeddingDownNat.extendFunctor C).map
        (B.partialTotalEIntFiltrationObjIso 1).hom =
      (ComplexShape.embeddingDownNat.extendFunctor C).map
        (B.partialTotalMap (by decide : 0 ≤ 1))
    simpa only [CategoryTheory.Functor.map_comp, gIndex] using h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hmap

private def diagramIso : ComposableArrows.mk₂ completedF completedG ≅
    ComposableArrows.mk₂ zeroStep.f S.f :=
  ComposableArrows.isoMk₂ stageNegativeIso stageZeroIso stageOneIso
    (by
      have hz : IsZero (completed.obj ((-1 : ℤ) : EInt)) :=
        IsZero.of_iso (isZero_zero _) stageNegativeIso
      exact (hz.eq_of_src _ _).trans comp_zero.symm)
    finiteStageMap

private def sourceConeIso : CochainComplex.mappingCone completedG ≅ cone :=
  (HomotopyCategory.composableArrowsFunctor C).mapIso
    (ComposableArrows.δ₀Functor.mapIso diagramIso)
private def targetConeIso : CochainComplex.mappingCone completedF ≅
    CochainComplex.mappingCone zeroStep.f :=
  (HomotopyCategory.composableArrowsFunctor C).mapIso
    (ComposableArrows.δlastFunctor.mapIso diagramIso)

private def completedDelta : (F.shift (-1 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone completedG)) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone completedF)) :=
  B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide)
private def shiftedSourceHom : (F.shift (-1 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone completedG)) ⟶
    (F.shift (-1 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone) :=
  (F.shift (-1 : ℤ)).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map sourceConeIso.hom)
private def shiftedSourceInv : (F.shift (-1 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone) ⟶
    (F.shift (-1 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone completedG)) :=
  (F.shift (-1 : ℤ)).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map sourceConeIso.inv)
private def shiftedTargetHom : (F.shift (0 : ℤ)).obj
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone completedF)) ⟶
    (F.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone zeroStep.f)) :=
  (F.shift (0 : ℤ)).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map targetConeIso.hom)

private theorem completedTriangle_naturality :
    (F.shift (-1)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        sourceConeIso.hom) ≫
      F.homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj compositionTriangle)
        (-1) 0 (by decide) =
      B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
        (F.shift (0 : ℤ)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          targetConeIso.hom) := by
  let QF := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let c : cone ⟶ (CochainComplex.mappingCone zeroStep.f)⟦(1 : ℤ)⟧ :=
    compositionTriangle.mor₃
  let k : CochainComplex.mappingCone completedG ⟶
      (CochainComplex.mappingCone completedF)⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingConeCompTriangle completedF completedG).mor₃
  have hraw : sourceConeIso.hom ≫ c = k ≫ targetConeIso.hom⟦(1 : ℤ)⟧' :=
    CochainComplex.mappingConeCompTriangle_mor₃_naturality
      completedF completedG zeroStep.f S.f diagramIso.hom
  have hshift : QF.map (targetConeIso.hom⟦(1 : ℤ)⟧') ≫
      (QF.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone zeroStep.f) =
      (QF.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone completedF) ≫
        (QF.map targetConeIso.hom)⟦(1 : ℤ)⟧' :=
    QF.commShiftIso_hom_naturality targetConeIso.hom (1 : ℤ)
  have hm : QF.map sourceConeIso.hom ≫ ShiftedHom.map c QF =
      ShiftedHom.map k QF ≫ (QF.map targetConeIso.hom)⟦(1 : ℤ)⟧' := by
    calc
      _ = QF.map (sourceConeIso.hom ≫ c) ≫
          (QF.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone zeroStep.f) := by
        rw [ShiftedHom.map, QF.map_comp]
        simp only [Category.assoc]
      _ = QF.map (k ≫ targetConeIso.hom⟦(1 : ℤ)⟧') ≫
          (QF.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone zeroStep.f) :=
        congrArg (fun f => QF.map f ≫ (QF.commShiftIso (1 : ℤ)).hom.app
          (CochainComplex.mappingCone zeroStep.f)) hraw
      _ = QF.map k ≫ QF.map (targetConeIso.hom⟦(1 : ℤ)⟧') ≫
          (QF.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone zeroStep.f) := by
        rw [QF.map_comp]
        simp only [Category.assoc]
      _ = QF.map k ≫ (QF.commShiftIso (1 : ℤ)).hom.app
          (CochainComplex.mappingCone completedF) ≫
          (QF.map targetConeIso.hom)⟦(1 : ℤ)⟧' :=
        congrArg (fun f => QF.map k ≫ f) hshift
      _ = _ := by simp only [ShiftedHom.map, Category.assoc]
  have hc : compositionDelta = F.shiftMap (ShiftedHom.map c QF) (-1) 0 (by decide) := rfl
  have hk : completedDelta = F.shiftMap (ShiftedHom.map k QF) (-1) 0 (by decide) := by
    calc
      _ = F.homologySequenceδ
          (QF.mapTriangle.obj (CochainComplex.mappingConeCompTriangle completedF completedG))
          (-1) 0 (by decide) :=
        partialTotalSpectralObject_δ B fIndex gIndex (-1) 0 (by decide)
      _ = _ := rfl
  change shiftedSourceHom ≫ compositionDelta = completedDelta ≫ shiftedTargetHom
  rw [hc, hk]
  calc
    _ = F.shiftMap (QF.map sourceConeIso.hom ≫ ShiftedHom.map c QF)
        (-1) 0 (by decide) :=
      (F.shiftMap_comp' (QF.map sourceConeIso.hom) (ShiftedHom.map c QF)
        (-1) 0 (by decide)).symm
    _ = F.shiftMap (ShiftedHom.map k QF ≫ (QF.map targetConeIso.hom)⟦(1 : ℤ)⟧')
        (-1) 0 (by decide) :=
      congrArg (fun f => F.shiftMap f (-1) 0 (by decide)) hm
    _ = _ := F.shiftMap_comp (ShiftedHom.map k QF) (QF.map targetConeIso.hom)
      (-1) 0 (by decide)

private def completedInput : Q ⟶ ((B.partialTotalSpectralObject.H (-1)).obj
    (ComposableArrows.mk₁ gIndex)) :=
  triangleInput ≫ (F.shift (-1)).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map sourceConeIso.inv)
private def completedRecover : ((B.partialTotalSpectralObject.H 0).obj
    (ComposableArrows.mk₁ fIndex)) ⟶ Q :=
  (F.shift (0 : ℤ)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
    targetConeIso.hom) ≫ compositionRecover

private theorem completed_boundary_value : completedInput ≫
    B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
      completedRecover = 𝟙 Q := by
  let QF := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hn : shiftedSourceHom ≫ compositionDelta = completedDelta ≫ shiftedTargetHom :=
    completedTriangle_naturality
  have hQ : QF.map sourceConeIso.inv ≫ QF.map sourceConeIso.hom = 𝟙 (QF.obj cone) := by
    calc
      _ = QF.map (sourceConeIso.inv ≫ sourceConeIso.hom) := (QF.map_comp _ _).symm
      _ = QF.map (𝟙 cone) := congrArg QF.map sourceConeIso.inv_hom_id
      _ = _ := QF.map_id cone
  have hcancel : shiftedSourceInv ≫ shiftedSourceHom =
      𝟙 ((F.shift (-1 : ℤ)).obj (QF.obj cone)) := by
    calc
      _ = (F.shift (-1 : ℤ)).map
          (QF.map sourceConeIso.inv ≫ QF.map sourceConeIso.hom) :=
        ((F.shift (-1 : ℤ)).map_comp _ _).symm
      _ = (F.shift (-1 : ℤ)).map (𝟙 (QF.obj cone)) :=
        congrArg ((F.shift (-1 : ℤ)).map) hQ
      _ = _ := (F.shift (-1 : ℤ)).map_id (QF.obj cone)
  change triangleInput ≫ shiftedSourceInv ≫ completedDelta ≫ shiftedTargetHom ≫
    compositionRecover = 𝟙 Q
  calc
    _ = triangleInput ≫ shiftedSourceInv ≫
        (completedDelta ≫ shiftedTargetHom) ≫ compositionRecover := by
      simp only [Category.assoc]
    _ = triangleInput ≫ shiftedSourceInv ≫
        (shiftedSourceHom ≫ compositionDelta) ≫ compositionRecover :=
      congrArg (fun f => triangleInput ≫ shiftedSourceInv ≫ f ≫ compositionRecover) hn.symm
    _ = triangleInput ≫ (shiftedSourceInv ≫ shiftedSourceHom) ≫ compositionDelta ≫
        compositionRecover := by simp only [Category.assoc]
    _ = triangleInput ≫ compositionDelta ≫ compositionRecover := by
      calc
        _ = triangleInput ≫ 𝟙 ((F.shift (-1 : ℤ)).obj (QF.obj cone)) ≫
            compositionDelta ≫ compositionRecover :=
          congrArg (fun f => triangleInput ≫ f ≫ compositionDelta ≫ compositionRecover) hcancel
        _ = _ := congrArg (fun f => triangleInput ≫ f ≫ compositionRecover)
          (Category.id_comp compositionDelta)
    _ = 𝟙 Q := composition_boundary_value

example : completedInput ≫ B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
    completedRecover = 𝟙 Q := completed_boundary_value

example : (completedInput ≫ B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
    completedRecover).hom (1 : ℚ) = (1 : ℚ) := by
  rw [completed_boundary_value]
  rfl

example : completedInput ≫ B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
    completedRecover ≠ -𝟙 Q := by
  rw [completed_boundary_value]
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℚ)
  norm_num at hv

private def stepDouble : S ⟶ S :=
  ((ComplexShape.embeddingDownNat.extendFunctor C).mapShortComplex).map
    (B.partialTotalStepShortComplexMap double 1)
private def coneDouble : cone ⟶ cone := CochainComplex.mappingCone.map S.f S.f
  stepDouble.τ₁ stepDouble.τ₂ stepDouble.comm₁₂.symm

private theorem double_cell_zero : (double.f 0).f 0 = doubleQ := by
  change (((2 : ℕ) • 𝟙 B).f 0).f 0 = doubleQ
  simp [doubleQ, two_nsmul]
private theorem double_cell_one : (double.f 1).f 0 = doubleQ := by
  change (((2 : ℕ) • 𝟙 B).f 1).f 0 = doubleQ
  simp [doubleQ, two_nsmul]

private theorem lowerLift_double : lowerLift ≫ stepDouble.τ₁.f 0 = doubleQ ≫ lowerLift := by
  have hcomponent : lowerChart.inv ≫ stepDouble.τ₁.f 0 =
      (B.partialTotalHom double 0).f 0 ≫ lowerChart.inv := by
    change ((B.partialTotal 0).extendXIso ComplexShape.embeddingDownNat embedding_zero).inv ≫
        (HomologicalComplex.extendMap (B.partialTotalHom double 0)
          ComplexShape.embeddingDownNat).f 0 =
      (B.partialTotalHom double 0).f 0 ≫
        ((B.partialTotal 0).extendXIso ComplexShape.embeddingDownNat embedding_zero).inv
    rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat embedding_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hraw : lowerChain ≫ (B.partialTotalHom double 0).f 0 = doubleQ ≫ lowerChain := by
    dsimp only [lowerChain]
    rw [B.partialTotalComponent_naturality]
    change (double.f 0).f 0 ≫ lowerChain = doubleQ ≫ lowerChain
    rw [double_cell_zero]
  simpa only [lowerLift, Category.assoc, hcomponent] using
    congrArg (fun f => f ≫ lowerChart.inv) hraw

private theorem upperLift_double : upperLift ≫ stepDouble.τ₂.f (-1) = doubleQ ≫ upperLift := by
  have hcomponent : upperChart.inv ≫ stepDouble.τ₂.f (-1) =
      (B.partialTotalHom double 1).f 1 ≫ upperChart.inv := by
    change ((B.partialTotal 1).extendXIso ComplexShape.embeddingDownNat embedding_one).inv ≫
        (HomologicalComplex.extendMap (B.partialTotalHom double 1)
          ComplexShape.embeddingDownNat).f (-1) =
      (B.partialTotalHom double 1).f 1 ≫
        ((B.partialTotal 1).extendXIso ComplexShape.embeddingDownNat embedding_one).inv
    rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat embedding_one]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hraw : upperChain ≫ (B.partialTotalHom double 1).f 1 = doubleQ ≫ upperChain := by
    dsimp only [upperChain]
    rw [B.partialTotalComponent_naturality]
    change (double.f 1).f 0 ≫ upperChain = doubleQ ≫ upperChain
    rw [double_cell_one]
  simpa only [upperLift, Category.assoc, hcomponent] using
    congrArg (fun f => f ≫ upperChart.inv) hraw

private theorem coneInput_double : coneInput ≫ coneDouble.f (-1) = doubleQ ≫ coneInput := by
  have hleft : (CochainComplex.mappingCone.inl S.f).v 0 (-1) (by decide) ≫
      coneDouble.f (-1) = stepDouble.τ₁.f 0 ≫
        (CochainComplex.mappingCone.inl S.f).v 0 (-1) (by decide) := by
    simp only [coneDouble, CochainComplex.mappingCone.map,
      CochainComplex.mappingCone.inl_v_desc_f,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.ofHom_v]
  have hright : (CochainComplex.mappingCone.inr S.f).f (-1) ≫
      coneDouble.f (-1) = stepDouble.τ₂.f (-1) ≫
        (CochainComplex.mappingCone.inr S.f).f (-1) := by
    simp only [coneDouble, CochainComplex.mappingCone.map,
      CochainComplex.mappingCone.inr_f_desc_f, HomologicalComplex.comp_f]
  have hl := congrArg
    (fun f => f ≫ (CochainComplex.mappingCone.inl S.f).v 0 (-1) (by decide))
    lowerLift_double
  have hr := congrArg
    (fun f => f ≫ (CochainComplex.mappingCone.inr S.f).f (-1)) upperLift_double
  simp only [Category.assoc] at hl hr
  simp only [coneInput, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    hleft, hright, hl, hr, Preadditive.comp_add, Preadditive.comp_neg]

private theorem coneClass_double : coneClass ≫ HomologicalComplex.homologyMap coneDouble (-1) =
    doubleQ ≫ coneClass := by
  have hcycles : cone.liftCycles coneInput 0 next_neg_one coneInput_closed ≫
      HomologicalComplex.cyclesMap coneDouble (-1) =
      doubleQ ≫ cone.liftCycles coneInput 0 next_neg_one coneInput_closed := by
    apply (cancel_mono (cone.iCycles (-1))).mp
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i]
    exact coneInput_double
  calc
    _ = (cone.liftCycles coneInput 0 next_neg_one coneInput_closed ≫
        HomologicalComplex.cyclesMap coneDouble (-1)) ≫ cone.homologyπ (-1) := by
      simp only [coneClass, Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = doubleQ ≫ coneClass := by
      simpa only [coneClass, Category.assoc] using
        congrArg (fun f => f ≫ cone.homologyπ (-1)) hcycles

example : (coneClass ≫ HomologicalComplex.homologyMap coneDouble (-1) ≫
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (-1)).inv.app cone ≫
    F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide) ≫
    triangleRecover).hom (1 : ℚ) = (2 : ℚ) := by
  simp only [← Category.assoc]
  rw [coneClass_double]
  simp only [Category.assoc]
  change (doubleQ ≫ triangleInput ≫
    F.homologySequenceδ (CochainComplex.mappingCone.triangleh S.f) (-1) 0 (by decide) ≫
    triangleRecover).hom (1 : ℚ) = 2
  rw [triangle_boundary_value, Category.comp_id]
  norm_num [doubleQ, two_nsmul]

example : hS.δ (-1) 0 (by decide) ≫ HomologicalComplex.homologyMap stepDouble.τ₁ 0 =
    HomologicalComplex.homologyMap stepDouble.τ₃ (-1) ≫ hS.δ (-1) 0 (by decide) :=
  HomologicalComplex.HomologySequence.δ_naturality stepDouble hS hS (-1) 0 (by decide)

example : (coneClass ≫ HomologicalComplex.homologyMap coneDouble (-1) ≫
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (-1)).inv.app cone ≫
    (F.shift (-1)).map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map sourceConeIso.inv) ≫
    B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
    completedRecover).hom (1 : ℚ) = (2 : ℚ) := by
  simp only [← Category.assoc]
  rw [coneClass_double]
  simp only [Category.assoc]
  change (doubleQ ≫ completedInput ≫
    B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide) ≫
    completedRecover).hom (1 : ℚ) = 2
  rw [completed_boundary_value, Category.comp_id]
  norm_num [doubleQ, two_nsmul]

example : (double.f 1).f 0 ≠ 𝟙 Q := by
  rw [double_cell_one]
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℚ)
  norm_num [doubleQ, two_nsmul] at hv

private def totalZeroDetector : total.X 0 ⟶ Q :=
  B.totalDesc (fun i j hij => by
    change i + j = 0 at hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    exact 𝟙 Q)

private lemma lowerCell_detector : lowerCell ≫ totalZeroDetector = 𝟙 Q := by
  dsimp only [lowerCell, totalZeroDetector]
  rw [B.ι_totalDesc]
  rfl

private def totalOneDetector : total.X 1 ⟶ Q :=
  B.totalDesc (fun i j hij => by
    change i + j = 1 at hij
    by_cases hi : i = 1
    · subst i
      have hj : j = 0 := by omega
      subst j
      exact 𝟙 Q
    · exact 0)

private lemma upperCell_detector : upperCell ≫ totalOneDetector = 𝟙 Q := by
  dsimp only [upperCell, totalOneDetector]
  rw [B.ι_totalDesc]
  simp only [dite_true]
  rfl

private def finiteOneDetector :
    (∐ fun p : Fin 2 => (B.X p.1).X (1 - p.1)) ⟶ Q :=
  Sigma.desc (Fin.cases (0 : (B.X 0).X 1 ⟶ Q)
    (fun p : Fin 1 => by
      have hp : p = 0 := Subsingleton.elim _ _
      subst p
      exact 𝟙 Q))

private lemma totalChart_coordinate :
    upperCell ≫ (firstQuadrantTotalXIso B 1).hom ≫ finiteOneDetector = 𝟙 Q := by
  dsimp only [upperCell, HomologicalComplex₂.ιTotal,
    CategoryTheory.GradedObject.ιMapObj, CategoryTheory.GradedObject.mapObjFun,
    firstQuadrantTotalXIso, Sigma.whiskerEquiv]
  erw [Sigma.ι_comp_map'_assoc]
  dsimp only [finiteOneDetector]
  rw [Sigma.ι_comp_desc]
  change (eqToIso (rfl : Q = Q)).inv ≫ 𝟙 Q = 𝟙 Q
  rfl

private lemma retainedLower_coordinate :
    lowerCell ≫ totalToPartialTotal B 0 0 ≫ (B.partialTotalι 0).f 0 ≫
      totalZeroDetector = 𝟙 Q := by
  calc
    _ = lowerCell ≫ (totalToPartialTotal B 0 0 ≫ (B.partialTotalι 0).f 0) ≫
        totalZeroDetector := by simp only [Category.assoc]
    _ = lowerCell ≫ totalZeroDetector := by
      rw [totalToPartialTotal_comp_partialTotalι_f_of_le B 0 0 le_rfl]
      simp only [Category.id_comp]
    _ = 𝟙 Q := lowerCell_detector

/-- Retraction at cut zero retains the raw lower cell and kills the raw upper cell. -/
example : (lowerCell ≫ totalToPartialTotal B 0 0 ≫
    (B.partialTotalι 0).f 0 ≫ totalZeroDetector).hom (1 : ℚ) = 1 ∧
      (upperCell ≫ totalToPartialTotal B 0 1).hom (1 : ℚ) = 0 := by
  refine ⟨ConcreteCategory.congr_hom retainedLower_coordinate (1 : ℚ), ?_⟩
  have hz := ιTotal_totalToPartialTotal B 0 1 1 0 rfl
  simp only [dite_eq_right (by decide : ¬ (1 : ℕ) ≤ 0)] at hz
  exact ConcreteCategory.congr_hom hz (1 : ℚ)

/-- The degreewise isomorphism is evaluated on the raw full-total generator, not its inverse. -/
example : (upperCell ≫ (partialTotalXIsoOfLE B 1 1 le_rfl).inv ≫
    (partialTotalXIsoOfLE B 1 1 le_rfl).hom ≫ totalOneDetector).hom (1 : ℚ) = 1 := by
  have h : upperCell ≫ (partialTotalXIsoOfLE B 1 1 le_rfl).inv ≫
      (partialTotalXIsoOfLE B 1 1 le_rfl).hom ≫ totalOneDetector = 𝟙 Q := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using upperCell_detector
  exact ConcreteCategory.congr_hom h (1 : ℚ)

/-- The finite antidiagonal presentation detects the actual degree-one summand as one. -/
example : (upperCell ≫ (firstQuadrantTotalXIso B 1).hom ≫ finiteOneDetector).hom
    (1 : ℚ) = 1 :=
  ConcreteCategory.congr_hom totalChart_coordinate (1 : ℚ)

private lemma doubleLower_coordinate :
    lowerChain ≫ ((horizontalTotalFilteredObjectMap double).natTrans.app 0).f 0 ≫
        (B.partialTotalι 0).f 0 ≫ totalZeroDetector = doubleQ := by
  have hs : ((horizontalTotalFilteredObjectMap double).natTrans.app 0).f 0 =
      (B.partialTotalHom double 0).f 0 :=
    congrArg (fun f => f.f 0) (horizontalTotalFilteredObjectMap_natTrans_app double 0)
  have hn := HomologicalComplex.congr_hom (B.partialTotalHom_ι_naturality double 0) 0
  simp only [HomologicalComplex.comp_f] at hn
  have hcoord : lowerChain ≫ (B.partialTotalHom double 0).f 0 ≫
      (B.partialTotalι 0).f 0 ≫ totalZeroDetector = doubleQ := by
    have hn' := congrArg
      (fun f => lowerChain ≫ f ≫ totalZeroDetector) hn
    simp only [Category.assoc] at hn'
    rw [hn']
    simp only [← Category.assoc]
    rw [lowerChain_total]
    rw [lowerCell, HomologicalComplex₂.ιTotal_map]
    rw [double_cell_zero]
    change doubleQ ≫ lowerCell ≫ totalZeroDetector = doubleQ
    simp only [Category.assoc, lowerCell_detector, Category.comp_id]
  have he := congrArg
    (fun f => lowerChain ≫ f ≫ (B.partialTotalι 0).f 0 ≫ totalZeroDetector) hs
  exact he.trans hcoord

/-- The filtered-object functor applies the actual nonidentity bicomplex map on the stage. -/
example : (lowerChain ≫
    (((horizontalTotalFilteredObjectFunctor (C := C)).map double).natTrans.app 0).f 0 ≫
    (B.partialTotalι 0).f 0 ≫ totalZeroDetector).hom (1 : ℚ) = 2 := by
  change (lowerChain ≫ ((horizontalTotalFilteredObjectMap double).natTrans.app 0).f 0 ≫
    (B.partialTotalι 0).f 0 ≫ totalZeroDetector).hom (1 : ℚ) = 2
  have h := ConcreteCategory.congr_hom doubleLower_coordinate (1 : ℚ)
  norm_num [doubleQ, two_nsmul] at h ⊢
  exact h

/-- Completed filtration packaging retains the actual canonical transition coordinates. -/
example : (lowerChain ≫ (B.partialTotalEIntFiltrationObjIso 0).inv.f 0 ≫
    ((horizontalCompleteTotalFiltration B).diagram.map
      (homOfLE (show ((0 : ℤ) : EInt) ≤ ((1 : ℤ) : EInt) by decide))).f 0 ≫
    (B.partialTotalEIntFiltrationObjIso 1).hom.f 0 ≫ (B.partialTotalι 1).f 0 ≫
    totalZeroDetector).hom (1 : ℚ) = 1 := by
  have hm := HomologicalComplex.congr_hom
    (B.partialTotalEIntFiltrationObjIso_inv_comp_map (by decide : 0 ≤ 1)) 0
  simp only [HomologicalComplex.comp_f] at hm
  have hi := HomologicalComplex.congr_hom
    (B.partialTotalMap_comp_partialTotalι (by decide : 0 ≤ 1)) 0
  simp only [HomologicalComplex.comp_f] at hi
  have ht : lowerChain ≫ (B.partialTotalEIntFiltrationObjIso 0).inv.f 0 ≫
      (B.partialTotalEIntFiltration.map
        (homOfLE (show ((0 : ℤ) : EInt) ≤ ((1 : ℤ) : EInt) by decide))).f 0 ≫
      (B.partialTotalEIntFiltrationObjIso 1).hom.f 0 ≫ (B.partialTotalι 1).f 0 ≫
      totalZeroDetector = 𝟙 Q := by
    calc
      _ = lowerChain ≫
          ((B.partialTotalEIntFiltrationObjIso 0).inv.f 0 ≫
            (B.partialTotalEIntFiltration.map
              (homOfLE (show ((0 : ℤ) : EInt) ≤ ((1 : ℤ) : EInt) by decide))).f 0 ≫
            (B.partialTotalEIntFiltrationObjIso 1).hom.f 0) ≫
          (B.partialTotalι 1).f 0 ≫ totalZeroDetector := by simp only [Category.assoc]
      _ = lowerChain ≫ (B.partialTotalMap (by decide : 0 ≤ 1)).f 0 ≫
          (B.partialTotalι 1).f 0 ≫ totalZeroDetector := by rw [hm]
      _ = lowerChain ≫ (B.partialTotalι 0).f 0 ≫ totalZeroDetector := by
        simpa only [Category.assoc] using
          congrArg (fun f => lowerChain ≫ f ≫ totalZeroDetector) hi
      _ = lowerCell ≫ totalZeroDetector := by rw [← Category.assoc, lowerChain_total]
      _ = 𝟙 Q := lowerCell_detector
  exact ConcreteCategory.congr_hom ht (1 : ℚ)

/-! The finite and completed spectral APIs are evaluated on the same preformed cone class.
The completed degree comparison is tested on the independent raw upper cell in each direction. -/

private abbrev finiteArrow : (0 : ℕ) ⟶ (1 : ℕ) := homOfLE (by decide)

private def finiteSpectralInput : Q ⟶
    ((horizontalFiltrationSpectralObject B).H (-1)).obj
      (ComposableArrows.mk₁ finiteArrow) := triangleInput

private def finiteSpectralDetector :
    ((horizontalFiltrationSpectralObject B).H (-1)).obj
      (ComposableArrows.mk₁ finiteArrow) ⟶ Q := triangleDelta ≫ triangleRecover

/-- The finite cochain diagram uses the actual inclusion between the two nonzero stages. -/
example : (horizontalFiltrationCochainDiagram B).map finiteArrow = S.f := rfl

/-- The finite triangulated relative object is the quotient of the preformed cone. -/
example : (horizontalFiltrationTriangulatedSpectralObject B).ω₁.obj
    (ComposableArrows.mk₁ finiteArrow) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj cone := rfl

/-- The finite abelian spectral term detects the independently projected cone class as one. -/
example : (finiteSpectralInput ≫ finiteSpectralDetector).hom (1 : ℚ) = (1 : ℚ) ∧
    finiteSpectralInput ≠ 0 := by
  have h : finiteSpectralInput ≫ finiteSpectralDetector = 𝟙 Q := by
    change triangleInput ≫ (triangleDelta ≫ triangleRecover) = 𝟙 Q
    simpa only [triangleDelta, Category.assoc] using triangle_boundary_value
  refine ⟨?_, ?_⟩
  · rw [h]
    rfl
  · intro hz
    have hv : (finiteSpectralInput ≫ finiteSpectralDetector).hom (1 : ℚ) = (1 : ℚ) := by
      rw [h]
      rfl
    rw [hz, zero_comp] at hv
    change (0 : ℚ) = (1 : ℚ) at hv
    exact (by decide : (0 : ℚ) ≠ 1) hv

/-- The completed preadditive construction agrees with the canonical abelian specialization. -/
example : horizontalCompleteFiltrationTriangulatedSpectralObject B =
    B.partialTotalHomotopySpectralObject := rfl

private def completedTriangularClass : Q ⟶
    (((horizontalCompleteFiltrationTriangulatedSpectralObject B).mapHomologicalFunctor F).H 0).obj
      (ComposableArrows.mk₁ fIndex) :=
  completedInput ≫ B.partialTotalSpectralObject.δ fIndex gIndex (-1) 0 (by decide)

/-- Its relative term at minus-one to zero retains the nonzero incoming class. -/
example : (completedTriangularClass ≫ completedRecover).hom (1 : ℚ) = (1 : ℚ) := by
  change (completedInput ≫ B.partialTotalSpectralObject.δ
    fIndex gIndex (-1) 0 (by decide) ≫ completedRecover).hom (1 : ℚ) = 1
  rw [completed_boundary_value]
  rfl

private abbrev completedStageChart :
    B.partialTotalEIntFiltration.obj ((1 : ℤ) : EInt) ≅ B.partialTotal 1 :=
  CategoryTheory.Functor.nonnegativeIntObjIso B.partialTotalFunctor (1 : ℤ) (by decide)

private abbrev completedDegreeIso :=
  partialTotalEIntFiltrationXIsoOfLE B (1 : ℤ) (by decide) 1 (by decide)

private def independentCompletedUpper :
    Q ⟶ (B.partialTotalEIntFiltration.obj ((1 : ℤ) : EInt)).X 1 :=
  upperChain ≫ completedStageChart.inv.f 1

private theorem upperCell_projection :
    upperCell ≫ totalToPartialTotal B 1 1 = upperChain := by
  have h := ιTotal_totalToPartialTotal B 1 1 1 0 rfl
  simp only [dite_eq_left (by decide : (1 : ℕ) ≤ 1)] at h
  exact h

private theorem completedDegree_inverse_raw_coordinate :
    upperCell ≫ completedDegreeIso.inv ≫ completedStageChart.hom.f 1 = upperChain := by
  change upperCell ≫ (totalToPartialTotal B 1 1 ≫ completedStageChart.inv.f 1) ≫
    completedStageChart.hom.f 1 = upperChain
  have hc := HomologicalComplex.congr_hom completedStageChart.inv_hom_id 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hc
  calc
    _ = (upperCell ≫ totalToPartialTotal B 1 1) ≫
        (completedStageChart.inv.f 1 ≫ completedStageChart.hom.f 1) := by
      simp only [Category.assoc]
    _ = upperCell ≫ totalToPartialTotal B 1 1 := by
      erw [hc, Category.comp_id]
    _ = upperChain := upperCell_projection

/-- The completed-stage inverse alone sends the raw upper total cell to its upper coordinate. -/
example : upperCell ≫ completedDegreeIso.inv ≫ completedStageChart.hom.f 1 = upperChain :=
  completedDegree_inverse_raw_coordinate

/-- The forward comparison reads one on a stage element formed without its tested inverse. -/
example : (independentCompletedUpper ≫ completedDegreeIso.hom ≫ totalOneDetector).hom
    (1 : ℚ) = (1 : ℚ) := by
  change ((upperChain ≫ completedStageChart.inv.f 1) ≫
    (completedStageChart.hom.f 1 ≫ (B.partialTotalι 1).f 1) ≫ totalOneDetector).hom
      (1 : ℚ) = 1
  have hc := HomologicalComplex.congr_hom completedStageChart.inv_hom_id 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hc
  have hraw : (upperChain ≫ completedStageChart.inv.f 1) ≫
      (completedStageChart.hom.f 1 ≫ (B.partialTotalι 1).f 1) ≫ totalOneDetector = 𝟙 Q := by
    calc
      _ = upperChain ≫ (completedStageChart.inv.f 1 ≫ completedStageChart.hom.f 1) ≫
          (B.partialTotalι 1).f 1 ≫ totalOneDetector := by
        simp only [Category.assoc]
      _ = upperChain ≫ (B.partialTotalι 1).f 1 ≫ totalOneDetector := by
        erw [hc, Category.id_comp]
      _ = 𝟙 Q := by
        rw [← Category.assoc, upperChain_total, upperCell_detector]
  exact ConcreteCategory.congr_hom hraw (1 : ℚ)

private abbrev fullUpperFiber :
    TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) 1 :=
  ⟨(1, 0), rfl⟩

private abbrev filteredUpperFiber :
    {pq : TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) 1 //
      pq.val.1 ≤ 1} :=
  ⟨fullUpperFiber, by decide⟩

private def nativeUpperFiberEquiv :
    {pq : TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) 1 //
      pq.val.1 ≤ 1} ≃
      TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) 1 :=
  Equiv.subtypeUnivEquiv (by
    intro pq
    have hpq := pq.property
    change pq.val.1 + pq.val.2 = 1 at hpq
    omega)

/-- Both directions of the filtered-fiber equivalence retain the concrete upper pair. -/
example : (nativeUpperFiberEquiv filteredUpperFiber).val = (1, 0) ∧
    ((nativeUpperFiberEquiv.symm fullUpperFiber).val).val = (1, 0) :=
  ⟨rfl, rfl⟩

end FirstQuadrantCanonicalValueClients.Connecting

end
