/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.SpectralObject.FirstPage
import Mathlib.Tactic
import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore
import MathlibExt.Algebra.Homology.PartialTotalFirstPageDifferential
import MathlibExt.Algebra.Homology.PartialTotalHorizontalRowCocycle
import MathlibExt.Algebra.Homology.PartialTotalSuccessorCochainSplitting
import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
import MathlibExt.Algebra.Homology.PartialTotalStepVanishing
import MathlibExt.Algebra.Homology.PartialTotalTailFunctoriality
import MathlibExt.Algebra.Homology.SpectralSequence.TwoColumnHomological
import MathlibExtTest.Algebra.Homology.TwoRowFixture
meta import Lean.Elab.Tactic.Omega

/-!
# Partial-total first-page, retained-tail and survivor coordinates

A rational two-row bicomplex supplies an independently formed cone class and horizontal
cochain. The incoming first-page differential and the horizontal map both have unit coordinate.
Integer generators in cells `(2,0)` and `(0,0)` test the retained tail and two-column survivors.
The tail is zero in degrees zero and one; its degree `n+2` retains restricted degree `n`.
All input classes come from raw cycles and native homology projections.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex₂
open MathlibExtTest.Algebra.Homology.TwoRowFixture

namespace PartialTotalFocusedCoordinateClients.IncomingHorizontal

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev B := horizontalIdentity
private abbrev e := ComplexShape.embeddingDownNat
private abbrev R (p : ℕ) := B.totalRow p
private abbrev ER (p : ℕ) := (R p).extend e

private lemma horizontal_d : B.d 1 0 = 𝟙 verticalRow :=
  ChainComplex.mk_d_1_0 _ _ _ _ _ _ _

private lemma row_d_zero (p : ℕ) (hp : p ≤ 1) (i j : ℕ) : (R p).d i j = 0 := by
  by_cases hi : p ≤ i
  · by_cases hj : p ≤ j
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [B.totalRow_d_eq p a b (p + a) (p + b) rfl rfl]
      have hz : (B.X p).d a b = 0 := by
        cases p with
        | zero => rfl
        | succ p =>
          have h : p = 0 := by omega
          subst p
          rfl
      rw [hz, smul_zero, zero_comp, comp_zero]
    · exact (B.totalRow_isZero_X p j (by omega)).eq_of_tgt _ _
  · exact (B.totalRow_isZero_X p i (by omega)).eq_of_src _ _

private lemma extended_d_zero (p : ℕ) (hp : p ≤ 1) (i j : ℤ) : (ER p).d i j = 0 := by
  cases hi : e.r i with
  | none => exact ((R p).isZero_extend_X' e i hi).eq_of_src _ _
  | some a =>
    cases hj : e.r j with
    | none => exact ((R p).isZero_extend_X' e j hj).eq_of_tgt _ _
    | some b =>
      rw [(R p).extend_d_eq e (e.f_eq_of_r_eq_some hi) (e.f_eq_of_r_eq_some hj),
        row_d_zero p hp, zero_comp, comp_zero]

private abbrev rowX (p : ℕ) (hp : p ≤ 1) : (R p).X p ≅ Q := by
  cases p with
  | zero => exact B.totalRowXIso 0 0 0 rfl
  | succ p =>
    have h : p = 0 := by omega
    subst p
    exact B.totalRowXIso 1 0 1 rfl

private lemma rowX_zero (hp : (0 : ℕ) ≤ 1) :
    rowX 0 hp = B.totalRowXIso 0 0 0 rfl := rfl

private lemma rowX_one (hp : (1 : ℕ) ≤ 1) :
    rowX 1 hp = B.totalRowXIso 1 0 1 rfl := rfl

private abbrev extendedX (p : ℕ) (hp : p ≤ 1) : (ER p).X (-(p : ℤ)) ≅ Q :=
  (R p).extendXIso e (i := p) (i' := -(p : ℤ)) rfl ≪≫ rowX p hp

private abbrev zeroH (K : CochainComplex C ℤ) (i : ℤ) (hd : ∀ a b, K.d a b = 0) :
    K.homology i ≅ K.X i :=
  (ShortComplex.LeftHomologyData.ofZeros (K.sc i) (hd _ _) (hd _ _)).homologyIso

private lemma projectedClass_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (i j : ℤ) (hnext : (ComplexShape.up ℤ).next i = j)
    (k : Q ⟶ K.X i) (hk : k ≫ K.d i j = 0) :
    (K.liftCycles k j hnext hk ≫ K.homologyπ i) ≫ HomologicalComplex.homologyMap φ i =
      L.liftCycles (k ≫ φ.f i) j hnext (by
        rw [Category.assoc, φ.comm, ← Category.assoc, hk, zero_comp]) ≫ L.homologyπ i := by
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]

private abbrev rowH (p : ℕ) (hp : p ≤ 1) : (R p).homology p ≅ Q :=
  ((R p).extendHomologyIso e (j := p) (j' := -(p : ℤ)) rfl).symm ≪≫
    zeroH (ER p) (-(p : ℤ)) (extended_d_zero p hp) ≪≫ extendedX p hp

private abbrev extendedClass (p : ℕ) (hp : p ≤ 1) : Q ⟶ (ER p).homology (-(p : ℤ)) :=
  (ER p).liftCycles (extendedX p hp).inv (-(p : ℤ) + 1)
    ((ComplexShape.up ℤ).next_eq' rfl) (by rw [extended_d_zero p hp, comp_zero]) ≫
      (ER p).homologyπ (-(p : ℤ))

private lemma extendedClass_coordinate (p : ℕ) (hp : p ≤ 1) :
    extendedClass p hp ≫ (zeroH (ER p) (-(p : ℤ)) (extended_d_zero p hp)).hom ≫
      (extendedX p hp).hom = 𝟙 Q := by
  let D := ShortComplex.LeftHomologyData.ofZeros ((ER p).sc (-(p : ℤ)))
    (extended_d_zero p hp _ _) (extended_d_zero p hp _ _)
  change ((ER p).sc (-(p : ℤ))).liftCycles (extendedX p hp).inv _ ≫
    ((ER p).sc (-(p : ℤ))).homologyπ ≫ D.homologyIso.hom ≫ (extendedX p hp).hom = _
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    ← Category.assoc, ShortComplex.LeftHomologyData.liftCycles_comp_cyclesIso_hom]
  have h := D.liftK_i (extendedX p hp).inv (by
    change (extendedX p hp).inv ≫
      (ER p).d (-(p : ℤ)) ((ComplexShape.up ℤ).next (-(p : ℤ))) = 0
    rw [extended_d_zero p hp, comp_zero])
  have hi : D.π = D.i := rfl
  rw [hi, ← Category.assoc, h, Iso.inv_hom_id]

private abbrev rowClass (p : ℕ) (hp : p ≤ 1) : Q ⟶ (R p).homology p :=
  extendedClass p hp ≫ ((R p).extendHomologyIso e (j := p) (j' := -(p : ℤ)) rfl).hom

private lemma rowClass_coordinate (p : ℕ) (hp : p ≤ 1) :
    rowClass p hp ≫ (rowH p hp).hom = 𝟙 Q := by
  dsimp only [rowClass, rowH]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact extendedClass_coordinate p hp

private lemma horizontal_component_coordinate :
    (rowX 1 (by decide)).inv ≫ B.partialTotalHorizontalRowF 0 0 ≫
      (rowX 0 (by decide)).hom = 𝟙 Q := by
  rw [rowX_one, rowX_zero, B.partialTotalHorizontalRowF_eq 0 0, horizontal_d]
  let a : (R 1).X 1 ≅ Q := rowX 1 (by decide)
  let b : (R 0).X 0 ≅ Q := rowX 0 (by decide)
  change a.inv ≫ a.hom ≫ (𝟙 Q ≫ b.inv) ≫ b.hom = 𝟙 Q
  simp only [Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private lemma extended_coordinate_cancel (f : (R 1).X 1 ⟶ (R 0).X 0) :
    (extendedX 1 (by decide)).inv ≫
      (((R 1).extendXIso e (i := 1) (i' := -1) rfl).hom ≫ f ≫
        ((R 0).extendXIso e (i := 0) (i' := 0) rfl).inv) ≫
          (extendedX 0 (by decide)).hom =
      (rowX 1 (by decide)).inv ≫ f ≫ (rowX 0 (by decide)).hom := by
  dsimp only [extendedX]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

private lemma cochain_component_coordinate :
    (extendedX 1 (by decide)).inv ≫
      (B.partialTotalHorizontalRowCochain 0).v (-1) 0 rfl ≫
      (extendedX 0 (by decide)).hom = 𝟙 Q := by
  have hv : (B.partialTotalHorizontalRowCochain 0).v (-1) 0 rfl =
      ((R 1).extendXIso e (i := 1) (i' := -1) rfl).hom ≫
        B.partialTotalHorizontalRowF 0 0 ≫
          ((R 0).extendXIso e (i := 0) (i' := 0) rfl).inv :=
    B.partialTotalHorizontalRowCochain_v 0 0
  have h := congrArg
    (fun f : (ER 1).X (-1) ⟶ (ER 0).X 0 =>
      (extendedX 1 (by decide)).inv ≫ f ≫ (extendedX 0 (by decide)).hom) hv
  exact h.trans ((extended_coordinate_cancel (B.partialTotalHorizontalRowF 0 0)).trans
    horizontal_component_coordinate)

private lemma shift_component_coordinate :
    (extendedX 1 (by decide)).inv ≫ (B.partialTotalHorizontalRowShift 0).f (-1) ≫
      (CochainComplex.shiftFunctorObjXIso (ER 0) 1 (-1) 0 rfl).hom ≫
      (extendedX 0 (by decide)).hom = 𝟙 Q := by
  have hv : (B.partialTotalHorizontalRowShift 0).f (-1) ≫
      (CochainComplex.shiftFunctorObjXIso (ER 0) 1 (-1) 0 rfl).hom =
      ((R 1).extendXIso e (i := 1) (i' := -1) rfl).hom ≫
        B.partialTotalHorizontalRowF 0 0 ≫
          ((R 0).extendXIso e (i := 0) (i' := 0) rfl).inv :=
    B.partialTotalHorizontalRowShift_f_comp_shiftIso 0 0
  have h := congrArg
    (fun f : (ER 1).X (-1) ⟶ (ER 0).X 0 =>
      (extendedX 1 (by decide)).inv ≫ f ≫ (extendedX 0 (by decide)).hom) hv
  exact h.trans ((extended_coordinate_cancel (B.partialTotalHorizontalRowF 0 0)).trans
    horizontal_component_coordinate)

private abbrev shiftedShortMap : (ER 1).sc (-1) ⟶ (ER 0).sc 0 :=
  (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) (-1)).map
      (B.partialTotalHorizontalRowShift 0) ≫
    (CochainComplex.shiftShortComplexFunctorIso C 1 (-1) 0 rfl).hom.app (ER 0)

private lemma horizontal_homology_coordinate :
    (rowH 1 (by decide)).inv ≫ B.partialTotalHorizontalRowHomology 0 0 ≫
      (rowH 0 (by decide)).hom = 𝟙 Q := by
  let D₁ := ShortComplex.LeftHomologyData.ofZeros ((ER 1).sc (-1))
    (extended_d_zero 1 (by decide) _ _) (extended_d_zero 1 (by decide) _ _)
  let D₀ := ShortComplex.LeftHomologyData.ofZeros ((ER 0).sc 0)
    (extended_d_zero 0 (by decide) _ _) (extended_d_zero 0 (by decide) _ _)
  let γ := ShortComplex.LeftHomologyMapData.ofZeros shiftedShortMap
    (extended_d_zero 1 (by decide) _ _) (extended_d_zero 1 (by decide) _ _)
    (extended_d_zero 0 (by decide) _ _) (extended_d_zero 0 (by decide) _ _)
  let e₁ : (ER 1).homology (-1) ≅ (R 1).homology 1 :=
    (R 1).extendHomologyIso e (j := 1) (j' := -1) rfl
  let e₀ : (ER 0).homology 0 ≅ (R 0).homology 0 :=
    (R 0).extendHomologyIso e (j := 0) (j' := 0) rfl
  have h : ShortComplex.homologyMap shiftedShortMap =
      D₁.homologyIso.hom ≫ shiftedShortMap.τ₂ ≫ D₀.homologyIso.inv :=
    γ.homologyMap_eq
  have hs : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (B.partialTotalHorizontalRowShift 0) (-1) 0 rfl =
      ShortComplex.homologyMap shiftedShortMap := by
    change HomologicalComplex.homologyMap (B.partialTotalHorizontalRowShift 0) (-1) ≫
      (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 rfl).hom.app (ER 0) = _
    rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
    exact (ShortComplex.homologyMap_comp _ _).symm
  have hsource : (rowH 1 (by decide)).inv =
      (extendedX 1 (by decide)).inv ≫ D₁.homologyIso.inv ≫ e₁.hom := rfl
  have htarget : (rowH 0 (by decide)).hom =
      e₀.inv ≫ D₀.homologyIso.hom ≫ (extendedX 0 (by decide)).hom := rfl
  have hmap : B.partialTotalHorizontalRowHomology 0 0 =
      e₁.inv ≫ ShortComplex.homologyMap shiftedShortMap ≫ e₀.hom := by
    change e₁.inv ≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (B.partialTotalHorizontalRowShift 0) (-1) 0 rfl ≫ e₀.hom = _
    exact congrArg
      (fun f : (ER 1).homology (-1) ⟶ (ER 0).homology 0 => e₁.inv ≫ f ≫ e₀.hom) hs
  rw [hsource, hmap, htarget]
  simp only [Category.assoc, e₁.hom_inv_id_assoc, e₀.hom_inv_id_assoc]
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (extendedX 1 (by decide)).inv ≫ (B.partialTotalHorizontalRowShift 0).f (-1) ≫
    (CochainComplex.shiftFunctorObjXIso (ER 0) 1 (-1) 0 rfl).hom ≫
      (extendedX 0 (by decide)).hom = _
  exact shift_component_coordinate

private abbrev P₀ := B.partialTotal 0
private abbrev P₁ := B.partialTotal 1
private abbrev S₁ := B.partialTotalStepCochainShortComplex 1
private abbrev stepCone := CochainComplex.mappingCone S₁.f

private abbrev lowerCell : Q ⟶ P₀.X 0 := B.partialTotalComponent 0 ⟨0, by decide⟩ 0 0 rfl
private abbrev upperCell : Q ⟶ P₁.X 1 := B.partialTotalComponent 1 ⟨1, by decide⟩ 0 1 rfl
private abbrev oldCell : Q ⟶ P₁.X 0 := B.partialTotalComponent 1 ⟨0, by decide⟩ 0 0 rfl

private lemma cells_inclusion : lowerCell ≫ (B.partialTotalMap (Nat.zero_le 1)).f 0 =
    oldCell := B.partialTotalComponent_partialTotalMap (Nat.zero_le 1) ⟨0, by decide⟩ 0 0 rfl

private lemma upperCell_d : upperCell ≫ P₁.d 1 0 = oldCell := by
  have hupper : upperCell ≫ (B.partialTotalι 1).f 1 =
      B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl :=
    B.partialTotalComponent_comp_partialTotalι 1 ⟨1, by decide⟩ 0 1 rfl
  have hold : oldCell ≫ (B.partialTotalι 1).f 0 =
      B.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl :=
    B.partialTotalComponent_comp_partialTotalι 1 ⟨0, by decide⟩ 0 0 rfl
  apply (cancel_mono ((B.partialTotalι 1).f 0)).1
  rw [Category.assoc, ← (B.partialTotalι 1).comm 1 0, ← Category.assoc, hupper, hold]
  change B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫
    (B.total (ComplexShape.down ℕ)).d 1 0 = B.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    B.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 0 rfl,
    B.d₂_eq_zero (ComplexShape.down ℕ) 1 0 0 (by
      intro h
      change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
      omega)]
  change (1 : ℤˣ) • ((B.d 1 0).f 0 ≫ B.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl) + 0 = _
  rw [one_smul, add_zero, horizontal_d, HomologicalComplex.id_f]
  let ι : Q ⟶ (B.total (ComplexShape.down ℕ)).X 0 :=
    B.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
  change (𝟙 Q) ≫ ι = ι
  exact Category.id_comp ι

private abbrev lowerLift : Q ⟶ S₁.X₁.X 0 :=
  lowerCell ≫ (P₀.extendXIso e (i := 0) (i' := 0) rfl).inv
private abbrev upperLift : Q ⟶ S₁.X₂.X (-1) :=
  upperCell ≫ (P₁.extendXIso e (i := 1) (i' := -1) rfl).inv

private lemma lifted_boundary : lowerLift ≫ S₁.f.f 0 = upperLift ≫ S₁.X₂.d (-1) 0 := by
  change (lowerCell ≫ (P₀.extendXIso e (i := 0) (i' := 0) rfl).inv) ≫
      (HomologicalComplex.extendMap (B.partialTotalMap (Nat.zero_le 1)) e).f 0 =
    (upperCell ≫ (P₁.extendXIso e (i := 1) (i' := -1) rfl).inv) ≫
      (P₁.extend e).d (-1) 0
  rw [HomologicalComplex.extendMap_f _ e (i := 0) (i' := 0) rfl,
    P₁.extend_d_eq e (i := 1) (i' := -1) (j := 0) (j' := 0) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f ≫ (P₁.extendXIso e (i := 0) (i' := 0) rfl).inv)
    (cells_inclusion.trans upperCell_d.symm)

private lemma lower_d_zero : S₁.X₁.d 0 1 = 0 := by
  exact P₀.extend_d_from_eq_zero e 0 1 0 rfl (by decide)

private abbrev coneInput : Q ⟶ stepCone.X (-1) :=
  -(lowerLift ≫ (CochainComplex.mappingCone.inl S₁.f).v 0 (-1) rfl) +
    upperLift ≫ (CochainComplex.mappingCone.inr S₁.f).f (-1)

private lemma coneInput_cycle : coneInput ≫ stepCone.d (-1) 0 = 0 := by
  rw [coneInput, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_d S₁.f 0 (-1) 1 rfl rfl,
    lower_d_zero, zero_comp, sub_zero, Category.assoc,
    CochainComplex.mappingCone.inr_f_d, ← Category.assoc, lifted_boundary,
    ← Category.assoc]
  exact neg_add_cancel _

private abbrev coneClass : Q ⟶ stepCone.homology (-1) :=
  stepCone.liftCycles coneInput 0 ((ComplexShape.up ℤ).next_eq' rfl) coneInput_cycle ≫
    stepCone.homologyπ (-1)

private lemma upper_quotient : upperLift ≫ S₁.g.f (-1) = (extendedX 1 (by decide)).inv := by
  change (upperCell ≫ (P₁.extendXIso e (i := 1) (i' := -1) rfl).inv) ≫
    (HomologicalComplex.extendMap (B.partialTotalRowQuotient 1) e).f (-1) = _
  rw [HomologicalComplex.extendMap_f _ e (i := 1) (i' := -1) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [B.partialTotalComponent_comp_partialTotalRowQuotient_assoc]
  rfl

private lemma coneInput_desc :
    coneInput ≫ (CochainComplex.mappingCone.descShortComplex S₁).f (-1) =
      (extendedX 1 (by decide)).inv := by
  rw [coneInput, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_descShortComplex_f S₁ 0 (-1) rfl,
    comp_zero, neg_zero, zero_add, Category.assoc,
    CochainComplex.mappingCone.inr_f_descShortComplex_f]
  exact upper_quotient

private lemma step_row_iso : B.partialTotalStepCochainX₃Iso 1 = Iso.refl (ER 1) := by
  change (e.extendFunctor C).mapIso (Iso.refl (R 1)) = Iso.refl _
  simp

private lemma step_row_homology (i : ℤ) :
    (HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso 1) i).hom =
      𝟙 ((ER 1).homology i) := by
  have he : (B.partialTotalStepCochainX₃Iso 1 : ER 1 ≅ ER 1) = Iso.refl (ER 1) :=
    step_row_iso
  have hf : (B.partialTotalStepCochainX₃Iso 1).hom = 𝟙 (ER 1) := congrArg Iso.hom he
  change HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 1).hom i = _
  exact (congrArg (fun f : ER 1 ⟶ ER 1 => HomologicalComplex.homologyMap f i) hf).trans
    (HomologicalComplex.homologyMap_id (ER 1) i)

private lemma cone_comparison_coordinate :
    coneClass ≫ (B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
      (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
        (extendedX 1 (by decide)).hom = 𝟙 Q := by
  let desc : stepCone ⟶ ER 1 := CochainComplex.mappingCone.descShortComplex S₁
  let : QuasiIso (CochainComplex.mappingCone.descShortComplex S₁) :=
    CochainComplex.mappingCone.quasiIso_descShortComplex (B.partialTotalStepCochainShortExact 1)
  have hcmp : (B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom =
      HomologicalComplex.homologyMap desc (-1) := by
    change HomologicalComplex.homologyMap desc (-1) ≫
      (HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso 1) (-1)).hom = _
    exact (congrArg
      (fun f : (ER 1).homology (-1) ⟶ (ER 1).homology (-1) =>
        HomologicalComplex.homologyMap desc (-1) ≫ f) (step_row_homology (-1))).trans
      (Category.comp_id _)
  have hdesc : coneInput ≫ desc.f (-1) = (extendedX 1 (by decide)).inv := coneInput_desc
  have hc : coneClass ≫ HomologicalComplex.homologyMap desc (-1) =
      extendedClass 1 (by decide) := by
    let k : Q ⟶ (ER 1).X (-1) := coneInput ≫ desc.f (-1)
    have hk : k ≫ (ER 1).d (-1) 0 = 0 := by
      dsimp only [k]
      rw [Category.assoc, desc.comm, ← Category.assoc, coneInput_cycle, zero_comp]
    let c : Q ⟶ (ER 1).cycles (-1) := (ER 1).liftCycles k 0
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hk
    let t : Q ⟶ (ER 1).cycles (-1) := (ER 1).liftCycles (extendedX 1 (by decide)).inv 0
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega)))
      (by rw [extended_d_zero 1 (by decide), comp_zero])
    have hn : coneClass ≫ HomologicalComplex.homologyMap desc (-1) =
        c ≫ (ER 1).homologyπ (-1) :=
      projectedClass_naturality desc (-1) 0
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega)))
        coneInput coneInput_cycle
    have hct : c = t := by
      apply (cancel_mono ((ER 1).iCycles (-1))).1
      dsimp only [c, t]
      rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
      exact hdesc
    have ht : t ≫ (ER 1).homologyπ (-1) = extendedClass 1 (by decide) := by rfl
    exact hn.trans ((congrArg (fun u : Q ⟶ (ER 1).cycles (-1) =>
      u ≫ (ER 1).homologyπ (-1)) hct).trans ht)
  calc
    coneClass ≫ (B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
        (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
          (extendedX 1 (by decide)).hom =
      (coneClass ≫ HomologicalComplex.homologyMap desc (-1)) ≫
        (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
          (extendedX 1 (by decide)).hom := by simp only [hcmp, Category.assoc]
    _ = extendedClass 1 (by decide) ≫
        (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
          (extendedX 1 (by decide)).hom := congrArg (fun f =>
            f ≫ (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
              (extendedX 1 (by decide)).hom) hc
    _ = 𝟙 Q := extendedClass_coordinate 1 (by decide)

private abbrev upperStage := B.partialTotalCochainFiltration.obj (((1 : ℤ) : EInt))

private abbrev upperStageIso : upperStage ≅ P₁.extend e :=
  (e.extendFunctor C).mapIso (B.partialTotalEIntFiltrationObjIso 1)

private abbrev adjacentInput : Q ⟶ upperStage.X (-1) :=
  upperLift ≫ upperStageIso.inv.f (-1)

private lemma adjacent_middle_component :
    adjacentInput ≫ ((B.partialTotalE₁AdjacentDiagramIso 1 0).hom.app 1).f (-1) =
      upperLift := by
  dsimp only [HomologicalComplex₂.partialTotalE₁AdjacentDiagramIso]
  change adjacentInput ≫ ((B.partialTotalE₁CochainStepIso 1 0).app 1).hom.f (-1) = _
  have he : (B.partialTotalE₁CochainStepIso 1 0).app 1 = upperStageIso := by
    apply Iso.ext
    ext n
    dsimp only [HomologicalComplex₂.partialTotalE₁CochainStepIso,
      HomologicalComplex₂.partialTotalE₁StepIso, HomologicalComplex₂.partialTotalE₁StepIsoSucc,
      HomologicalComplex₂.partialTotalE₁UpperIso, upperStageIso]
    rfl
  rw [he]
  have h := HomologicalComplex.congr_hom upperStageIso.inv_hom_id (-1)
  have hc : upperStageIso.inv.f (-1) ≫ upperStageIso.hom.f (-1) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using h
  dsimp only [adjacentInput]
  erw [Category.assoc, hc, Category.comp_id]

private lemma adjacent_middle_coordinate :
    adjacentInput ≫ ((B.partialTotalE₁AdjacentDiagramIso 1 0).hom.app 1).f (-1) ≫
      S₁.g.f (-1) ≫ (extendedX 1 (by decide)).hom = 𝟙 Q := by
  erw [← Category.assoc adjacentInput, adjacent_middle_component,
    ← Category.assoc upperLift, upper_quotient, Iso.inv_hom_id]

private lemma adjacent_zero_map_eq :
    B.partialTotalE₁AdjacentCochainMap 0 0 = S₁.f := by
  let e₀ := B.partialTotalE₁CochainStepIso 0 0
  let e₁ := B.partialTotalE₁CochainStepIso 1 0
  have hmid : e₁.app 0 = e₀.app 1 := by
    apply Iso.ext
    ext n
    dsimp only [e₀, e₁, HomologicalComplex₂.partialTotalE₁CochainStepIso,
      HomologicalComplex₂.partialTotalE₁StepIso, HomologicalComplex₂.partialTotalE₁StepIsoZero,
      HomologicalComplex₂.partialTotalE₁StepIsoSucc,
      HomologicalComplex₂.partialTotalE₁LowerSuccIso,
      HomologicalComplex₂.partialTotalE₁UpperIso]
    rfl
  have h := CategoryTheory.ComposableArrows.naturality' e₁.hom 0 1
  change B.partialTotalE₁CoreSuccessorMap 0 0 ≫ (e₁.app 1).hom =
    (e₁.app 0).hom ≫ S₁.f at h
  change (e₀.app 1).inv ≫ B.partialTotalE₁CoreSuccessorMap 0 0 ≫ (e₁.app 1).hom = _
  erw [h, hmid, Iso.inv_hom_id_assoc]

/-- The degree-one horizontal cochain has its independently computed value on the source cell. -/
example : ((extendedX 1 (by decide)).inv ≫
    (B.partialTotalHorizontalRowCochain 0).v (-1) 0 rfl ≫
    (extendedX 0 (by decide)).hom).hom (1 : ℚ) = 1 := by
  rw [cochain_component_coordinate]
  rfl

/-- The shifted map from the actual horizontal cocycle has the same cell coordinate. -/
example : ((extendedX 1 (by decide)).inv ≫ (B.partialTotalHorizontalRowShift 0).f (-1) ≫
    (CochainComplex.shiftFunctorObjXIso (ER 0) 1 (-1) 0 rfl).hom ≫
    (extendedX 0 (by decide)).hom).hom (1 : ℚ) = 1 := by
  rw [shift_component_coordinate]
  rfl

/-- The independent shift-induced horizontal homology map sends the raw unit class to one. -/
example : ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalHorizontalRowHomology 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 := by
  have hc : rowClass 1 (by decide) = (rowH 1 (by decide)).inv := by
    apply (cancel_mono (rowH 1 (by decide)).hom).1
    exact (rowClass_coordinate 1 (by decide)).trans (rowH 1 (by decide)).inv_hom_id.symm
  rw [hc]
  have h := ConcreteCategory.congr_hom horizontal_homology_coordinate (1 : ℚ)
  exact h

/-- The actual cone-to-row comparison detects the supported step cycle with coefficient one. -/
example : ((B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
    (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
    (extendedX 1 (by decide)).hom).hom (coneClass.hom (1 : ℚ)) = 1 := by
  exact ConcreteCategory.congr_hom cone_comparison_coordinate (1 : ℚ)

/-- This cone class is nonzero, independently witnessed by the actual row-comparison coordinate. -/
example : coneClass.hom (1 : ℚ) ≠ 0 := by
  intro h
  have hc := ConcreteCategory.congr_hom cone_comparison_coordinate (1 : ℚ)
  change ((B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
    (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
    (extendedX 1 (by decide)).hom).hom (coneClass.hom (1 : ℚ)) = 1 at hc
  rw [h, map_zero] at hc
  exact zero_ne_one hc

/-- A supported component of the adjacent-diagram isomorphism retains the actual row generator. -/
example : (((B.partialTotalE₁AdjacentDiagramIso 1 0).hom.app 1).f (-1) ≫
    S₁.g.f (-1) ≫ (extendedX 1 (by decide)).hom).hom
      (adjacentInput.hom (1 : ℚ)) = 1 := by
  exact ConcreteCategory.congr_hom adjacent_middle_coordinate (1 : ℚ)

private abbrev rowDiffS₀ := B.partialTotalStepCochainShortComplex 0
private abbrev rowDiffCone₀ := CochainComplex.mappingCone rowDiffS₀.f
private abbrev rowDiffHF := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
private abbrev rowDiffCore :=
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

private abbrev rowDiffStepBoundary : stepCone ⟶ rowDiffCone₀⟦(1 : ℤ)⟧ :=
  (CochainComplex.mappingConeCompTriangle rowDiffS₀.f S₁.f).mor₃

private abbrev rowDiffTargetInput : Q ⟶ rowDiffCone₀.X 0 :=
  lowerLift ≫ (CochainComplex.mappingCone.inr rowDiffS₀.f).f 0

private lemma rowDiffLowerBoundary :
    coneInput ≫ (CochainComplex.mappingCone.triangle S₁.f).mor₃.f (-1) ≫
      (CochainComplex.shiftFunctorObjXIso S₁.X₁ 1 (-1) 0 rfl).hom = lowerLift := by
  rw [coneInput, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_triangle_mor₃_f_assoc S₁.f 0 (-1) rfl,
    Category.assoc, CochainComplex.mappingCone.inr_f_triangle_mor₃_f_assoc]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, zero_comp, comp_zero,
    add_zero]
  let sx : (S₁.X₁⟦(1 : ℤ)⟧).X (-1) ≅ S₁.X₁.X 0 :=
    CochainComplex.shiftFunctorObjXIso S₁.X₁ 1 (-1) 0 rfl
  change lowerLift ≫ sx.inv ≫ sx.hom = lowerLift
  exact (congrArg (fun f : S₁.X₁.X 0 ⟶ S₁.X₁.X 0 => lowerLift ≫ f) sx.inv_hom_id).trans
    (Category.comp_id lowerLift)

private lemma rowDiffBoundaryComponent :
    coneInput ≫ rowDiffStepBoundary.f (-1) ≫
      (CochainComplex.shiftFunctorObjXIso rowDiffCone₀ 1 (-1) 0 rfl).hom =
        rowDiffTargetInput := by
  let δ : stepCone ⟶ S₁.X₁⟦(1 : ℤ)⟧ := (CochainComplex.mappingCone.triangle S₁.f).mor₃
  let r : S₁.X₁ ⟶ rowDiffCone₀ := CochainComplex.mappingCone.inr rowDiffS₀.f
  let sx := CochainComplex.shiftFunctorObjXIso S₁.X₁ 1 (-1) 0 rfl
  let tx := CochainComplex.shiftFunctorObjXIso rowDiffCone₀ 1 (-1) 0 rfl
  have hcomp : rowDiffStepBoundary.f (-1) = δ.f (-1) ≫ (r⟦(1 : ℤ)⟧').f (-1) := rfl
  have hshift : (r⟦(1 : ℤ)⟧').f (-1) ≫ tx.hom = sx.hom ≫ r.f 0 := by
    change r.f 0 ≫ 𝟙 (rowDiffCone₀.X 0) = 𝟙 (S₁.X₁.X 0) ≫ r.f 0
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hlower : coneInput ≫ δ.f (-1) ≫ sx.hom = lowerLift := rowDiffLowerBoundary
  have htarget : lowerLift ≫ r.f 0 = rowDiffTargetInput := rfl
  calc
    coneInput ≫ rowDiffStepBoundary.f (-1) ≫ tx.hom =
        coneInput ≫ δ.f (-1) ≫ ((r⟦(1 : ℤ)⟧').f (-1) ≫ tx.hom) := by
      simp only [hcomp, Category.assoc]
    _ = coneInput ≫ δ.f (-1) ≫ (sx.hom ≫ r.f 0) :=
      congrArg (fun f => coneInput ≫ δ.f (-1) ≫ f) hshift
    _ = (coneInput ≫ δ.f (-1) ≫ sx.hom) ≫ r.f 0 := by
      simp only [Category.assoc]
    _ = lowerLift ≫ r.f 0 := congrArg (fun f => f ≫ r.f 0) hlower
    _ = rowDiffTargetInput := htarget

private lemma rowDiffTargetInputCycle :
    rowDiffTargetInput ≫ rowDiffCone₀.d 0 1 = 0 := by
  let k : Q ⟶ rowDiffS₀.X₂.X 0 := lowerLift
  let r : rowDiffS₀.X₂ ⟶ rowDiffCone₀ := CochainComplex.mappingCone.inr rowDiffS₀.f
  have htarget : rowDiffTargetInput = k ≫ r.f 0 := rfl
  have hd : rowDiffS₀.X₂.d 0 1 = 0 := lower_d_zero
  have hcomm : r.f 0 ≫ rowDiffCone₀.d 0 1 = rowDiffS₀.X₂.d 0 1 ≫ r.f 1 := r.comm 0 1
  calc
    rowDiffTargetInput ≫ rowDiffCone₀.d 0 1 = k ≫ r.f 0 ≫ rowDiffCone₀.d 0 1 := by
      simp only [htarget, Category.assoc]
    _ = k ≫ rowDiffS₀.X₂.d 0 1 ≫ r.f 1 := congrArg (fun f => k ≫ f) hcomm
    _ = 0 := by simp only [hd, comp_zero, zero_comp]

private abbrev rowDiffTargetClass : Q ⟶ rowDiffCone₀.homology 0 :=
  rowDiffCone₀.liftCycles rowDiffTargetInput 1
      ((ComplexShape.up ℤ).next_eq' rfl) rowDiffTargetInputCycle ≫
    rowDiffCone₀.homologyπ 0

private lemma rowDiffShiftMapClass :
    coneClass ≫ rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl =
      rowDiffTargetClass := by
  let f : Q ⟶ (rowDiffCone₀⟦(1 : ℤ)⟧).X (-1) :=
    coneInput ≫ rowDiffStepBoundary.f (-1)
  have hf : f ≫ (rowDiffCone₀⟦(1 : ℤ)⟧).d (-1) 0 = 0 := by
    dsimp only [f]
    rw [Category.assoc, rowDiffStepBoundary.comm (-1) 0, ← Category.assoc,
      coneInput_cycle, zero_comp]
  let σ : (rowDiffCone₀⟦(1 : ℤ)⟧).homology (-1) ≅ rowDiffCone₀.homology 0 :=
    (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 rfl).app rowDiffCone₀
  let m : stepCone.homology (-1) ⟶ rowDiffCone₀.homology 0 :=
    rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl
  let g : Q ⟶ rowDiffCone₀.X 0 :=
    f ≫ (CochainComplex.shiftFunctorObjXIso rowDiffCone₀ 1 (-1) 0 rfl).hom
  have hfg : f ≫ (CochainComplex.shiftFunctorObjXIso rowDiffCone₀ 1 (-1) 0 rfl).hom =
      rowDiffTargetInput := by
    simpa only [f, Category.assoc] using rowDiffBoundaryComponent
  have hg : g ≫ rowDiffCone₀.d 0 1 = 0 := by
    have harg : g = rowDiffTargetInput := hfg
    exact (congrArg (fun k : Q ⟶ rowDiffCone₀.X 0 => k ≫ rowDiffCone₀.d 0 1) harg).trans
      rowDiffTargetInputCycle
  have hm : m = HomologicalComplex.homologyMap rowDiffStepBoundary (-1) ≫ σ.hom := rfl
  have hn : coneClass ≫ HomologicalComplex.homologyMap rowDiffStepBoundary (-1) =
      (rowDiffCone₀⟦(1 : ℤ)⟧).liftCycles f 0
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hf ≫
        (rowDiffCone₀⟦(1 : ℤ)⟧).homologyπ (-1) := by
    have h := projectedClass_naturality rowDiffStepBoundary (-1) 0
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega)))
      coneInput coneInput_cycle
    simpa only [coneClass, f] using h
  have hs :
      (rowDiffCone₀⟦(1 : ℤ)⟧).liftCycles f 0
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hf ≫
        (rowDiffCone₀⟦(1 : ℤ)⟧).homologyπ (-1) =
      rowDiffCone₀.liftCycles g 1 ((ComplexShape.up ℤ).next_eq' rfl) hg ≫
        rowDiffCone₀.homologyπ 0 ≫ σ.inv :=
    CochainComplex.liftCycles_shift_homologyπ rowDiffCone₀ f 0
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hf 0 rfl 1
      ((ComplexShape.up ℤ).next_eq' rfl)
  have hp :
      ((rowDiffCone₀⟦(1 : ℤ)⟧).liftCycles f 0
          ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hf ≫
        (rowDiffCone₀⟦(1 : ℤ)⟧).homologyπ (-1)) ≫ σ.hom =
      rowDiffCone₀.liftCycles g 1 ((ComplexShape.up ℤ).next_eq' rfl) hg ≫
        rowDiffCone₀.homologyπ 0 := by
    have h := congrArg
      (fun u : Q ⟶ (rowDiffCone₀⟦(1 : ℤ)⟧).homology (-1) => u ≫ σ.hom) hs
    simpa only [Category.assoc, σ.inv_hom_id, Category.comp_id] using h
  change coneClass ≫ m = rowDiffTargetClass
  calc
    coneClass ≫ m = coneClass ≫ HomologicalComplex.homologyMap
        rowDiffStepBoundary (-1) ≫ σ.hom := by simp only [hm, Category.assoc]
    _ = ((rowDiffCone₀⟦(1 : ℤ)⟧).liftCycles f 0
          ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (-1) 0 (by omega))) hf ≫
        (rowDiffCone₀⟦(1 : ℤ)⟧).homologyπ (-1)) ≫ σ.hom := by
      simpa only [Category.assoc] using congrArg
        (fun u : Q ⟶ (rowDiffCone₀⟦(1 : ℤ)⟧).homology (-1) => u ≫ σ.hom) hn
    _ = rowDiffCone₀.liftCycles g 1 ((ComplexShape.up ℤ).next_eq' rfl) hg ≫
        rowDiffCone₀.homologyπ 0 := hp
    _ = rowDiffTargetClass := by
      let t : Q ⟶ rowDiffCone₀.cycles 0 := rowDiffCone₀.liftCycles rowDiffTargetInput 1
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by omega)))
        rowDiffTargetInputCycle
      have hcycles : rowDiffCone₀.liftCycles g 1
          ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by omega))) hg = t := by
        apply (cancel_mono (rowDiffCone₀.iCycles 0)).1
        dsimp only [t]
        rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
        exact hfg
      exact congrArg (fun u : Q ⟶ rowDiffCone₀.cycles 0 =>
        u ≫ rowDiffCone₀.homologyπ 0) hcycles

private lemma rowDiffZeroStepRowIso :
    B.partialTotalStepCochainX₃Iso 0 = Iso.refl (ER 0) := by
  change (e.extendFunctor C).mapIso (eqToIso
    (B.partialTotalStepShortComplex_X₃ 0)) = Iso.refl _
  have h : B.partialTotalStepShortComplex_X₃ 0 = rfl := Subsingleton.elim _ _
  rw [h]
  exact (e.extendFunctor C).mapIso_refl _

private lemma rowDiffTargetInputDesc :
    rowDiffTargetInput ≫
      (CochainComplex.mappingCone.descShortComplex rowDiffS₀).f 0 =
        (extendedX 0 (by decide)).inv := by
  let k : Q ⟶ rowDiffS₀.X₂.X 0 := lowerLift
  let r : rowDiffS₀.X₂ ⟶ rowDiffCone₀ := CochainComplex.mappingCone.inr rowDiffS₀.f
  let desc : rowDiffCone₀ ⟶ ER 0 := CochainComplex.mappingCone.descShortComplex rowDiffS₀
  have htarget : rowDiffTargetInput = k ≫ r.f 0 := rfl
  have hinr : r.f 0 ≫ desc.f 0 = rowDiffS₀.g.f 0 :=
    CochainComplex.mappingCone.inr_f_descShortComplex_f rowDiffS₀ 0
  have hquotient : k ≫ rowDiffS₀.g.f 0 = (extendedX 0 (by decide)).inv := by
    change (lowerCell ≫ (P₀.extendXIso e (i := 0) (i' := 0) rfl).inv) ≫
      (HomologicalComplex.extendMap (B.partialTotalRowQuotient 0) e).f 0 = _
    rw [HomologicalComplex.extendMap_f _ e (i := 0) (i' := 0) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [B.partialTotalComponent_comp_partialTotalRowQuotient_assoc]
    rfl
  have hfirst := congrArg
    (fun f : Q ⟶ rowDiffCone₀.X 0 => f ≫ desc.f 0) htarget
  have hsecond := (Category.assoc k (r.f 0) (desc.f 0)).trans
    (congrArg (fun f : rowDiffS₀.X₂.X 0 ⟶ (ER 0).X 0 => k ≫ f) hinr)
  exact eq_of_heq ((heq_of_eq hfirst).trans
    ((heq_of_eq hsecond).trans (heq_of_eq hquotient)))

private lemma rowDiffZeroStepRowHomology (i : ℤ) :
    (HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso 0) i).hom =
      𝟙 ((ER 0).homology i) := by
  have he : (B.partialTotalStepCochainX₃Iso 0 : ER 0 ≅ ER 0) = Iso.refl (ER 0) :=
    rowDiffZeroStepRowIso
  have hf : (B.partialTotalStepCochainX₃Iso 0).hom = 𝟙 (ER 0) := congrArg Iso.hom he
  change HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 0).hom i = _
  exact (congrArg (fun f : ER 0 ⟶ ER 0 => HomologicalComplex.homologyMap f i) hf).trans
    (HomologicalComplex.homologyMap_id (ER 0) i)

private lemma rowDiffTargetClassCoordinate :
    rowDiffTargetClass ≫
      (B.partialTotalStepConeExtendedRowHomologyIso 0 0).hom ≫
      (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
        (extendedX 0 (by decide)).hom = 𝟙 Q := by
  let desc : rowDiffCone₀ ⟶ ER 0 := CochainComplex.mappingCone.descShortComplex rowDiffS₀
  let : QuasiIso (CochainComplex.mappingCone.descShortComplex rowDiffS₀) :=
    CochainComplex.mappingCone.quasiIso_descShortComplex (B.partialTotalStepCochainShortExact 0)
  have hcmp : (B.partialTotalStepConeExtendedRowHomologyIso 0 0).hom =
      HomologicalComplex.homologyMap desc 0 := by
    change HomologicalComplex.homologyMap desc 0 ≫
      (HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso 0) 0).hom = _
    exact (congrArg
      (fun f : (ER 0).homology 0 ⟶ (ER 0).homology 0 =>
        HomologicalComplex.homologyMap desc 0 ≫ f) (rowDiffZeroStepRowHomology 0)).trans
      (Category.comp_id _)
  have hdesc : rowDiffTargetInput ≫ desc.f 0 = (extendedX 0 (by decide)).inv :=
    rowDiffTargetInputDesc
  have hc : rowDiffTargetClass ≫ HomologicalComplex.homologyMap desc 0 =
      extendedClass 0 (by decide) := by
    let k : Q ⟶ (ER 0).X 0 := rowDiffTargetInput ≫ desc.f 0
    have hk : k ≫ (ER 0).d 0 1 = 0 := by
      dsimp only [k]
      rw [Category.assoc, desc.comm, ← Category.assoc, rowDiffTargetInputCycle, zero_comp]
    let c : Q ⟶ (ER 0).cycles 0 := (ER 0).liftCycles k 1
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by omega))) hk
    let t : Q ⟶ (ER 0).cycles 0 := (ER 0).liftCycles (extendedX 0 (by decide)).inv 1
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by omega)))
      (by rw [extended_d_zero 0 (by decide), comp_zero])
    have hn : rowDiffTargetClass ≫ HomologicalComplex.homologyMap desc 0 =
        c ≫ (ER 0).homologyπ 0 :=
      projectedClass_naturality desc 0 1
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 (by omega)))
        rowDiffTargetInput rowDiffTargetInputCycle
    have hct : c = t := by
      apply (cancel_mono ((ER 0).iCycles 0)).1
      dsimp only [c, t]
      rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
      exact hdesc
    have ht : t ≫ (ER 0).homologyπ 0 = extendedClass 0 (by decide) := by rfl
    exact hn.trans ((congrArg (fun u : Q ⟶ (ER 0).cycles 0 =>
      u ≫ (ER 0).homologyπ 0) hct).trans ht)
  calc
    rowDiffTargetClass ≫ (B.partialTotalStepConeExtendedRowHomologyIso 0 0).hom ≫
        (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
          (extendedX 0 (by decide)).hom =
      (rowDiffTargetClass ≫ HomologicalComplex.homologyMap desc 0) ≫
        (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
          (extendedX 0 (by decide)).hom := by simp only [hcmp, Category.assoc]
    _ = extendedClass 0 (by decide) ≫
        (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
          (extendedX 0 (by decide)).hom := congrArg (fun f =>
            f ≫ (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
              (extendedX 0 (by decide)).hom) hc
    _ = 𝟙 Q := extendedClass_coordinate 0 (by decide)

private lemma rowDiffMiddleCharts :
    (B.partialTotalE₁CochainStepIso 1 0).app 0 =
      (B.partialTotalE₁CochainStepIso 0 0).app 1 := by
  apply Iso.ext
  ext n
  dsimp only [HomologicalComplex₂.partialTotalE₁CochainStepIso,
    HomologicalComplex₂.partialTotalE₁StepIso, HomologicalComplex₂.partialTotalE₁StepIsoZero,
    HomologicalComplex₂.partialTotalE₁StepIsoSucc,
    HomologicalComplex₂.partialTotalE₁LowerSuccIso,
    HomologicalComplex₂.partialTotalE₁UpperIso]
  rfl

private lemma rowDiffIntervalSquare :
    (B.partialTotalSpectralObjectHStepIso 1 0).hom ≫
      rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl =
        B.partialTotalSpectralObject.δ
          (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
          (homOfLE (show (0 : EInt) ≤ 1 by decide)) (-1) 0 rfl ≫
            (B.partialTotalSpectralObjectHStepIso 0 0).hom := by
  let e₀ := B.partialTotalE₁CochainStepIso 0 0
  let e₁ := B.partialTotalE₁CochainStepIso 1 0
  let f := B.partialTotalCochainFiltration.map
    (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
  let g := B.partialTotalCochainFiltration.map
    (homOfLE (show (0 : EInt) ≤ 1 by decide))
  let E := HomotopyCategory.spectralObjectMappingCone C
  let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let A := E.mapHomologicalFunctor F
  let ν₀ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0
  let ν₁ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (-1)
  let v₁ : (A.H (-1)).obj (ComposableArrows.mk₁ S₁.f) ≅ stepCone.homology (-1) :=
    ν₁.app stepCone
  let v₀ : (A.H 0).obj (ComposableArrows.mk₁ rowDiffS₀.f) ≅ rowDiffCone₀.homology 0 :=
    ν₀.app rowDiffCone₀
  let m : stepCone.homology (-1) ⟶ rowDiffCone₀.homology 0 :=
    rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl
  let a₁ : (A.H (-1)).obj (ComposableArrows.mk₁ g) ⟶ stepCone.homology (-1) :=
    (B.partialTotalSpectralObjectHStepIso 1 0).hom
  let a₀ : (A.H 0).obj (ComposableArrows.mk₁ f) ⟶ rowDiffCone₀.homology 0 :=
    (B.partialTotalSpectralObjectHStepIso 0 0).hom
  let db : (A.H (-1)).obj (ComposableArrows.mk₁ g) ⟶
      (A.H 0).obj (ComposableArrows.mk₁ f) :=
    B.partialTotalSpectralObject.δ
      (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
      (homOfLE (show (0 : EInt) ≤ 1 by decide)) (-1) 0 rfl
  have hmid : e₀.hom.app 1 = e₁.hom.app 0 := by
    change (e₀.app 1).hom = (e₁.app 0).hom
    exact congrArg
      (fun t : B.partialTotalCochainFiltration.obj (0 : EInt) ≅ S₁.X₁ => t.hom)
      rowDiffMiddleCharts.symm
  have hδ : (A.H (-1)).map e₁.hom ≫ A.δ rowDiffS₀.f S₁.f (-1) 0 rfl =
      A.δ f g (-1) 0 rfl ≫ (A.H 0).map e₀.hom :=
    A.δ_naturality f g rowDiffS₀.f S₁.f e₀.hom e₁.hom (-1) 0 hmid rfl
  have hs : A.δ rowDiffS₀.f S₁.f (-1) 0 rfl = v₁.hom ≫ m ≫ v₀.inv := by
    change F.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle rowDiffS₀.f S₁.f)) (-1) 0 rfl = _
    exact CochainComplex.homologySequenceδ_quotient_mapTriangle_obj _ (-1) 0 rfl
  have h₁ : (A.H (-1)).map e₁.hom ≫ v₁.hom = a₁ := by
    let φ : CochainComplex.mappingCone g ⟶ stepCone :=
      (HomotopyCategory.composableArrowsFunctor C).map e₁.hom
    change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) (-1)).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ≫
          ν₁.hom.app stepCone =
      ν₁.hom.app (CochainComplex.mappingCone g) ≫ HomologicalComplex.homologyMap φ (-1)
    exact ν₁.hom.naturality φ
  have h₀ : (A.H 0).map e₀.hom ≫ v₀.hom = a₀ := by
    let φ : CochainComplex.mappingCone f ⟶ rowDiffCone₀ :=
      (HomotopyCategory.composableArrowsFunctor C).map e₀.hom
    change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ≫
          ν₀.hom.app rowDiffCone₀ =
      ν₀.hom.app (CochainComplex.mappingCone f) ≫ HomologicalComplex.homologyMap φ 0
    exact ν₀.hom.naturality φ
  have hb : db = A.δ f g (-1) 0 rfl := by
    simp [db, A, E, f, g, HomologicalComplex₂.partialTotalSpectralObject,
      HomologicalComplex₂.partialTotalHomotopySpectralObject,
      CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor_δ,
      CategoryTheory.Functor.homologySequenceδ,
      CategoryTheory.Triangulated.SpectralObject.precomp,
      CategoryTheory.Triangulated.SpectralObject.triangle,
      CategoryTheory.Triangulated.SpectralObject.δ,
      CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
      HomotopyCategory.spectralObjectMappingCone, HomotopyCategory.composableArrowsFunctor,
      ComposableArrows.isoMk₁, CochainComplex.mappingCone.map_id,
      CategoryTheory.Functor.map_id]
    let t := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
      (CochainComplex.mappingConeCompTriangle f g)
    change F.shiftMap (t.mor₃ ≫ 𝟙 _) (-1) 0 rfl = F.shiftMap t.mor₃ (-1) 0 rfl
    exact congrArg (fun u : t.obj₃ ⟶ t.obj₁⟦(1 : ℤ)⟧ => F.shiftMap u (-1) 0 rfl)
      (Category.comp_id t.mor₃)
  change a₁ ≫ m = db ≫ a₀
  have hm₁ := congrArg
    (fun t : (A.H (-1)).obj (ComposableArrows.mk₁ g) ⟶ stepCone.homology (-1) => t ≫ m)
    h₁.symm
  have hstage := congrArg
    (fun t : (A.H (-1)).obj (ComposableArrows.mk₁ S₁.f) ⟶
      (A.H 0).obj (ComposableArrows.mk₁ rowDiffS₀.f) =>
        (A.H (-1)).map e₁.hom ≫ t ≫ v₀.hom) hs
  simp only [Category.assoc, v₀.inv_hom_id, Category.comp_id] at hstage
  have hnatural := congrArg
    (fun t : (A.H (-1)).obj (ComposableArrows.mk₁ g) ⟶
      (A.H 0).obj (ComposableArrows.mk₁ rowDiffS₀.f) => t ≫ v₀.hom) hδ
  simp only [Category.assoc] at hnatural
  have hboundary := congrArg
    (fun t : (A.H (-1)).obj (ComposableArrows.mk₁ g) ⟶
      (A.H 0).obj (ComposableArrows.mk₁ f) => t ≫ (A.H 0).map e₀.hom ≫ v₀.hom) hb.symm
  have hlast := congrArg
    (fun t : (A.H 0).obj (ComposableArrows.mk₁ f) ⟶ rowDiffCone₀.homology 0 => db ≫ t) h₀
  exact eq_of_heq ((heq_of_eq hm₁).trans
    ((heq_of_eq (Category.assoc ((A.H (-1)).map e₁.hom) v₁.hom m)).trans
      ((heq_of_eq hstage.symm).trans ((heq_of_eq hnatural).trans
        ((heq_of_eq hboundary).trans (heq_of_eq hlast))))))

private lemma rowDiffInConeCoordinates :
    B.partialTotalE₁RowDifferential 0 0 =
      (B.partialTotalStepE₁HomologyIso 1 0).inv ≫
        rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl ≫
          (B.partialTotalStepE₁HomologyIso 0 0).hom := by
  let X := B.partialTotalSpectralObject
  let x₁ : ((X.spectralSequence rowDiffCore).page 1).X (1, 0) ≅
      (X.H (-1)).obj (ComposableArrows.mk₁
        (homOfLE (show (0 : EInt) ≤ 1 by decide))) :=
    X.spectralSequenceFirstPageXIso rowDiffCore (1, 0)
      (rowDiffCore.i₁ (1, 0)) (rowDiffCore.i₂ (1, 0)) rfl rfl
      (rowDiffCore.deg (1, 0)) rfl
  let x₀ : ((X.spectralSequence rowDiffCore).page 1).X (0, 0) ≅
      (X.H 0).obj (ComposableArrows.mk₁
        (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))) :=
    X.spectralSequenceFirstPageXIso rowDiffCore (0, 0)
      (rowDiffCore.i₁ (0, 0)) (rowDiffCore.i₂ (0, 0)) rfl rfl
      (rowDiffCore.deg (0, 0)) rfl
  let h₁ : (X.H (-1)).obj (ComposableArrows.mk₁
      (homOfLE (show (0 : EInt) ≤ 1 by decide))) ≅ stepCone.homology (-1) :=
    B.partialTotalSpectralObjectHStepIso 1 0
  let h₀ : (X.H 0).obj (ComposableArrows.mk₁
      (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))) ≅ rowDiffCone₀.homology 0 :=
    B.partialTotalSpectralObjectHStepIso 0 0
  let r₁ : stepCone.homology (-1) ≅ (R 1).homology 1 := B.partialTotalStepE₁HomologyIso 1 0
  let r₀ : rowDiffCone₀.homology 0 ≅ (R 0).homology 0 := B.partialTotalStepE₁HomologyIso 0 0
  let m : stepCone.homology (-1) ⟶ rowDiffCone₀.homology 0 :=
    rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl
  let db : (X.H (-1)).obj (ComposableArrows.mk₁
      (homOfLE (show (0 : EInt) ≤ 1 by decide))) ⟶
      (X.H 0).obj (ComposableArrows.mk₁
        (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))) :=
    X.δ (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
      (homOfLE (show (0 : EInt) ≤ 1 by decide)) (-1) 0 rfl
  have hi : ((-1 : ℤ) : EInt) = rowDiffCore.i₁ (0, 0) := rfl
  have hj : (0 : EInt) = rowDiffCore.i₁ (1, 0) := rfl
  have hk : (1 : EInt) = rowDiffCore.i₂ (1, 0) := rfl
  have hn : (-1 : ℤ) = rowDiffCore.deg (1, 0) := rfl
  have hd : ((X.spectralSequence rowDiffCore).page 1).d (1, 0) (0, 0) =
      x₁.hom ≫ db ≫ x₀.inv := by
    exact X.spectralSequence_first_page_d_eq rowDiffCore (1, 0) (0, 0)
      (HomologicalComplex₂.coreE₁IncreasingHomologicalNat_rel_succ 0 0)
      ((-1 : ℤ) : EInt) (0 : EInt) (1 : EInt) hi hj hk (-1) 0 hn rfl
  have hδ : h₁.hom ≫ m = db ≫ h₀.hom := rowDiffIntervalSquare
  have hs : db = h₁.hom ≫ m ≫ h₀.inv := by
    apply (cancel_mono h₀.hom).1
    simpa only [Category.assoc, h₀.inv_hom_id, Category.comp_id] using hδ.symm
  calc
    B.partialTotalE₁RowDifferential 0 0 =
      (x₁ ≪≫ h₁ ≪≫ r₁).inv ≫ ((X.spectralSequence rowDiffCore).page 1).d (1, 0) (0, 0) ≫
        (x₀ ≪≫ h₀ ≪≫ r₀).hom := rfl
    _ = r₁.inv ≫ m ≫ r₀.hom := by
      simp only [Iso.trans_inv, Iso.trans_hom, hd, hs, Category.assoc,
        x₁.inv_hom_id_assoc, x₀.inv_hom_id_assoc, h₁.inv_hom_id_assoc,
        h₀.inv_hom_id_assoc]

private lemma rowDiffStepCoordinateOne :
    (B.partialTotalStepE₁HomologyIso 1 0).hom ≫ (rowH 1 (by decide)).hom =
      (B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
        (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
          (extendedX 1 (by decide)).hom := by
  let r : stepCone.homology (-1) ≅ (R 1).homology 1 := B.partialTotalStepE₁HomologyIso 1 0
  let c : stepCone.homology (-1) ≅ (ER 1).homology (-1) :=
    B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)
  let eH : (ER 1).homology (-1) ≅ (R 1).homology 1 :=
    (R 1).extendHomologyIso e (j := 1) (j' := -1) rfl
  let desc : stepCone ⟶ ER 1 := CochainComplex.mappingCone.descShortComplex S₁
  have hr : r.hom = c.hom ≫ eH.hom := by
    change HomologicalComplex.homologyMap desc (-1) ≫
      (HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 1).hom (-1) ≫ eH.hom) =
      (HomologicalComplex.homologyMap desc (-1) ≫
        HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 1).hom (-1)) ≫ eH.hom
    exact (Category.assoc _ _ _).symm
  have hrow : (rowH 1 (by decide)).hom = eH.inv ≫
      (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
        (extendedX 1 (by decide)).hom := rfl
  change r.hom ≫ (rowH 1 (by decide)).hom = c.hom ≫
    (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
      (extendedX 1 (by decide)).hom
  simp only [hr, hrow, Category.assoc, eH.hom_inv_id_assoc]

private lemma rowDiffStepCoordinateZero :
    (B.partialTotalStepE₁HomologyIso 0 0).hom ≫ (rowH 0 (by decide)).hom =
      (B.partialTotalStepConeExtendedRowHomologyIso 0 0).hom ≫
        (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
          (extendedX 0 (by decide)).hom := by
  let r : rowDiffCone₀.homology 0 ≅ (R 0).homology 0 := B.partialTotalStepE₁HomologyIso 0 0
  let c : rowDiffCone₀.homology 0 ≅ (ER 0).homology 0 :=
    B.partialTotalStepConeExtendedRowHomologyIso 0 0
  let eH : (ER 0).homology 0 ≅ (R 0).homology 0 :=
    (R 0).extendHomologyIso e (j := 0) (j' := 0) rfl
  let desc : rowDiffCone₀ ⟶ ER 0 := CochainComplex.mappingCone.descShortComplex rowDiffS₀
  have hr : r.hom = c.hom ≫ eH.hom := by
    change HomologicalComplex.homologyMap desc 0 ≫
      (HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 0).hom 0 ≫ eH.hom) =
      (HomologicalComplex.homologyMap desc 0 ≫
        HomologicalComplex.homologyMap (B.partialTotalStepCochainX₃Iso 0).hom 0) ≫ eH.hom
    exact (Category.assoc _ _ _).symm
  have hrow : (rowH 0 (by decide)).hom = eH.inv ≫
      (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
        (extendedX 0 (by decide)).hom := rfl
  change r.hom ≫ (rowH 0 (by decide)).hom = c.hom ≫
    (zeroH (ER 0) 0 (extended_d_zero 0 (by decide))).hom ≫
      (extendedX 0 (by decide)).hom
  simp only [hr, hrow, Category.assoc, eH.hom_inv_id_assoc]

private lemma rowDiffConeClassIsSource :
    coneClass ≫ (B.partialTotalStepE₁HomologyIso 1 0).hom =
      rowClass 1 (by decide) := by
  let r : stepCone.homology (-1) ≅ (R 1).homology 1 := B.partialTotalStepE₁HomologyIso 1 0
  change coneClass ≫ r.hom = rowClass 1 (by decide)
  apply (cancel_mono (rowH 1 (by decide)).hom).1
  calc
    (coneClass ≫ r.hom) ≫ (rowH 1 (by decide)).hom =
        coneClass ≫ (r.hom ≫ (rowH 1 (by decide)).hom) := Category.assoc _ _ _
    _ = coneClass ≫ ((B.partialTotalStepConeExtendedRowHomologyIso 1 (-1)).hom ≫
        (zeroH (ER 1) (-1) (extended_d_zero 1 (by decide))).hom ≫
          (extendedX 1 (by decide)).hom) := congrArg
            (fun f : stepCone.homology (-1) ⟶ Q => coneClass ≫ f) rowDiffStepCoordinateOne
    _ = 𝟙 Q := cone_comparison_coordinate
    _ = rowClass 1 (by decide) ≫ (rowH 1 (by decide)).hom :=
      (rowClass_coordinate 1 (by decide)).symm

private lemma rowDiffTargetClassIsOne :
    rowDiffTargetClass ≫ (B.partialTotalStepE₁HomologyIso 0 0).hom ≫
      (rowH 0 (by decide)).hom = 𝟙 Q := by
  let r : rowDiffCone₀.homology 0 ≅ (R 0).homology 0 := B.partialTotalStepE₁HomologyIso 0 0
  change rowDiffTargetClass ≫ r.hom ≫ (rowH 0 (by decide)).hom = 𝟙 Q
  have h := congrArg (fun f : rowDiffCone₀.homology 0 ⟶ Q => rowDiffTargetClass ≫ f)
    rowDiffStepCoordinateZero
  exact h.trans rowDiffTargetClassCoordinate

/-- Incoming page-one differential evaluated on the independently constructed row class.
The input is identified with the actual step-cone class, not chosen from this differential. -/
private lemma rowDiffActualGenerator :
    rowClass 1 (by decide) ≫ B.partialTotalE₁RowDifferential 0 0 ≫
      (rowH 0 (by decide)).hom = 𝟙 Q := by
  let r₁ : stepCone.homology (-1) ≅ (R 1).homology 1 := B.partialTotalStepE₁HomologyIso 1 0
  let r₀ : rowDiffCone₀.homology 0 ≅ (R 0).homology 0 := B.partialTotalStepE₁HomologyIso 0 0
  let m : stepCone.homology (-1) ⟶ rowDiffCone₀.homology 0 :=
    rowDiffHF.shiftMap rowDiffStepBoundary (-1) 0 rfl
  let d : (R 1).homology 1 ⟶ (R 0).homology 0 := B.partialTotalE₁RowDifferential 0 0
  have hsource : rowClass 1 (by decide) = coneClass ≫ r₁.hom :=
    rowDiffConeClassIsSource.symm
  have hd : d = r₁.inv ≫ m ≫ r₀.hom := rowDiffInConeCoordinates
  have hc : coneClass ≫ m = rowDiffTargetClass := rowDiffShiftMapClass
  change rowClass 1 (by decide) ≫ d ≫ (rowH 0 (by decide)).hom = 𝟙 Q
  calc
    rowClass 1 (by decide) ≫ d ≫ (rowH 0 (by decide)).hom =
        (coneClass ≫ m) ≫ r₀.hom ≫ (rowH 0 (by decide)).hom := by
      simp only [hsource, hd, Category.assoc, r₁.hom_inv_id_assoc]
    _ = rowDiffTargetClass ≫ r₀.hom ≫ (rowH 0 (by decide)).hom := congrArg
      (fun f : Q ⟶ rowDiffCone₀.homology 0 => f ≫ r₀.hom ≫ (rowH 0 (by decide)).hom) hc
    _ = 𝟙 Q := rowDiffTargetClassIsOne


/-- The incoming first-page differential sends the independently formed row unit to one. -/
example : ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalE₁RowDifferential 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom rowDiffActualGenerator) (1 : ℚ)
  change ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalE₁RowDifferential 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 at h
  exact h

/-- The incoming differential has a nonzero value on that same raw row class. -/
example : (B.partialTotalE₁RowDifferential 0 0).hom
    ((rowClass 1 (by decide)).hom (1 : ℚ)) ≠ 0 := by
  intro h
  have hc := ConcreteCategory.congr_hom rowDiffActualGenerator (1 : ℚ)
  change ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalE₁RowDifferential 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 at hc
  rw [h, map_zero] at hc
  exact zero_ne_one hc

/-- The actual connecting-map route sends the same independently formed
raw row unit to the positive coordinate one. -/
example : ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalE₁ConnectingDifferential 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom rowDiffActualGenerator) (1 : ℚ)
  change ((rowH 0 (by decide)).hom).hom
    ((B.partialTotalE₁RowDifferential 0 0).hom
      ((rowClass 1 (by decide)).hom (1 : ℚ))) = 1 at h
  rw [B.partialTotalE₁RowDifferential_eq_connectingDifferential 0 0] at h
  exact h


/-- The actual successor splitting section carries the degree-minus-one raw row unit
to the independently defined upper-stage lift. -/
private lemma successor_splitting_section_coordinate :
    (extendedX 1 (by decide)).inv ≫
        (B.partialTotalSuccessorCochainSplitting 0 (-1)).s = upperLift := by
  let a : (R 1).X 1 ≅ Q := rowX 1 (by decide)
  let s : (R 1).X 1 ⟶ P₁.X 1 := B.partialTotalRowQuotientSectionF 1 1
  let b : S₁.X₂.X (-1) ≅ P₁.X 1 :=
    P₁.extendXIso e (i := 1) (i' := -1) (show e.f 1 = -1 from rfl)
  let c : (ER 1).X (-1) ≅ (R 1).X 1 :=
    (R 1).extendXIso e (i := 1) (i' := -1) (show e.f 1 = -1 from rfl)
  have hsection : s = a.hom ≫ upperCell := by
    have h := B.partialTotalRowQuotientSectionF_eq 1 0 1 rfl
    dsimp only [s, a, rowX_one, upperCell,
      HomologicalComplex₂.partialTotalComponent,
      HomologicalComplex₂.partialTotalLastRowIso,
      HomologicalComplex₂.firstStupidTrunc, HomologicalComplex₂.partialTotal] at h ⊢
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h
  have hraw : a.inv ≫ s = upperCell := by
    exact (congrArg (fun f : (R 1).X 1 ⟶ P₁.X 1 => a.inv ≫ f) hsection).trans
      (a.inv_hom_id_assoc upperCell)
  have hs : (B.partialTotalSuccessorCochainSplitting 0 (-1)).s =
      c.hom ≫ s ≫ b.inv :=
    eq_of_heq (B.partialTotalSuccessorCochainSplitting_s 0 1)
  have he : (extendedX 1 (by decide)).inv = a.inv ≫ c.inv := rfl
  calc
    (extendedX 1 (by decide)).inv ≫
        (B.partialTotalSuccessorCochainSplitting 0 (-1)).s =
      (a.inv ≫ c.inv) ≫ (c.hom ≫ s ≫ b.inv) :=
        congrArg₂ (fun f g => f ≫ g) he hs
    _ = (a.inv ≫ s) ≫ b.inv := by
      simp only [Category.assoc, c.inv_hom_id_assoc]
    _ = upperCell ≫ b.inv :=
      congrArg (fun f : Q ⟶ P₁.X 1 => f ≫ b.inv) hraw
    _ = upperLift := rfl

/-- Evaluating the public splitting section on the preformed rational row unit gives
the upper lift, in degree minus one. -/
example : ((B.partialTotalSuccessorCochainSplitting 0 (-1)).s).hom
    (((extendedX 1 (by decide)).inv).hom (1 : ℚ)) = upperLift.hom (1 : ℚ) := by
  have h := ConcreteCategory.congr_hom successor_splitting_section_coordinate (1 : ℚ)
  change ((B.partialTotalSuccessorCochainSplitting 0 (-1)).s).hom
      (((extendedX 1 (by decide)).inv).hom (1 : ℚ)) = upperLift.hom (1 : ℚ) at h
  exact h

private lemma successor_splitting_retraction_after_d_coordinate :
    (upperLift ≫ S₁.X₂.d (-1) 0) ≫
        (B.partialTotalSuccessorCochainSplitting 0 0).r = lowerLift := by
  have hr : S₁.f.f 0 ≫ (B.partialTotalSuccessorCochainSplitting 0 0).r =
      𝟙 (S₁.X₁.X 0) :=
    (B.partialTotalSuccessorCochainSplitting 0 0).f_r
  rw [← lifted_boundary, Category.assoc, hr, Category.comp_id]

/-- After differentiating the raw upper lift from degree minus one to degree zero,
the public splitting retraction gives the independently defined lower lift. -/
example : ((B.partialTotalSuccessorCochainSplitting 0 0).r).hom
    ((S₁.X₂.d (-1) 0).hom (upperLift.hom (1 : ℚ))) = lowerLift.hom (1 : ℚ) := by
  have h := ConcreteCategory.congr_hom
    successor_splitting_retraction_after_d_coordinate (1 : ℚ)
  change ((B.partialTotalSuccessorCochainSplitting 0 0).r).hom
      ((S₁.X₂.d (-1) 0).hom (upperLift.hom (1 : ℚ))) = lowerLift.hom (1 : ℚ) at h
  exact h

end PartialTotalFocusedCoordinateClients.IncomingHorizontal

end

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open scoped ZeroObject

namespace PartialTotalFocusedCoordinateClients.RetainedTail

private abbrev C := ModuleCat ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev down := ComplexShape.down ℕ
private abbrev Bic := HomologicalComplex₂ C down down
private abbrev row := (HomologicalComplex.single C down 0).obj Z
private abbrev K : Bic := (HomologicalComplex.single (ChainComplex C ℕ) down 2).obj row
private abbrev T := K.total down
private abbrev S := (HomologicalComplex.single C down 2).obj Z
private abbrev e₂ := partialTotalOuterEmbedding 2
private abbrev B : Bic := K.restriction (c := down) e₂
private abbrev BT : ChainComplex C ℕ := HomologicalComplex₂.total B down
private abbrev E : ChainComplex C ℕ := BT.extend (c' := down) e₂
private abbrev quotientFunctor := partialTotalCokernelFunctor (A := C) 1
private abbrev Q : ChainComplex C ℕ := quotientFunctor.obj K
private abbrev π : T ⟶ Q := cokernel.π (K.partialTotalι 1)
private abbrev cellIso : (K.X 2).X 0 ≅ Z :=
  (HomologicalComplex.eval C down 0).mapIso
      (HomologicalComplex.singleObjXSelf down 2 row) ≪≫
    HomologicalComplex.singleObjXSelf down 0 Z

private abbrev restrictedCellIso : (B.X 0).X 0 ≅ Z :=
  (HomologicalComplex.eval C down 0).mapIso (K.restrictionXIso e₂ (i := 0) (i' := 2) rfl) ≪≫ cellIso

private lemma horizontal_zero (i j : ℕ) : K.d i j = 0 :=
  HomologicalComplex.single_obj_d down 2 row i j

private lemma vertical_zero (i j k : ℕ) : (K.X i).d j k = 0 := by
  by_cases hi : i = 2
  · subst i
    let a : K.X 2 ≅ row := HomologicalComplex.singleObjXSelf down 2 row
    apply (cancel_mono (a.hom.f k)).1
    simp only [← a.hom.comm j k,
      show row.d j k = 0 from HomologicalComplex.single_obj_d down 0 Z j k,
      comp_zero, zero_comp]
  · have hz : IsZero (K.X i) := HomologicalComplex.isZero_single_obj_X down 2 row i hi
    exact ((HomologicalComplex.eval C down j).map_isZero hz).eq_of_src _ _

private lemma total_zero (W : Bic)
    (hh : ∀ i j, W.d i j = 0) (hv : ∀ i j k, (W.X i).d j k = 0)
    (n m : ℕ) : (W.total down).d n m = 0 := by
  have h₁ : W.D₁ down n m = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j hij
    rw [W.ι_D₁ down n m i j hij, comp_zero]
    by_cases h : down.Rel i (down.next i)
    · rw [W.d₁_eq' down h j m, hh, HomologicalComplex.zero_f, zero_comp, smul_zero]
    · exact W.d₁_eq_zero down i j m h
  have h₂ : W.D₂ down n m = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j hij
    rw [W.ι_D₂ down n m i j hij, comp_zero]
    by_cases h : down.Rel j (down.next j)
    · rw [W.d₂_eq' down i h m, hv, zero_comp, smul_zero]
    · exact W.d₂_eq_zero down i j m h
  rw [HomologicalComplex₂.total_d, h₁, h₂, add_zero]

private lemma T_d_zero (n m : ℕ) : T.d n m = 0 :=
  total_zero K horizontal_zero vertical_zero n m

private lemma restricted_horizontal_zero (i j : ℕ) : B.d i j = 0 := by
  simp only [K.restriction_d_eq e₂ rfl rfl, horizontal_zero, comp_zero, zero_comp]

private lemma restricted_vertical_zero (i j k : ℕ) : (B.X i).d j k = 0 := by
  let a : B.X i ≅ K.X (i + 2) := K.restrictionXIso e₂ rfl
  apply (cancel_mono (a.hom.f k)).1
  simp only [← a.hom.comm j k, vertical_zero, comp_zero, zero_comp]

private lemma BT_d_zero (n m : ℕ) : BT.d n m = 0 :=
  total_zero B restricted_horizontal_zero restricted_vertical_zero n m

private lemma E_zero (n : ℕ) (hn : n < 2) : IsZero (E.X n) :=
  BT.isZero_extend_X e₂ n (by intro i hi; change i + 2 = n at hi; omega)

private lemma E_d_three_two : E.d 3 2 = 0 := by
  let a : E.X 3 ≅ BT.X 1 := BT.extendXIso e₂ (i := 1) (i' := 3) rfl
  let b : E.X 2 ≅ BT.X 0 := BT.extendXIso e₂ (i := 0) (i' := 2) rfl
  have hd := BT.extend_d_eq e₂ (i := 1) (j := 0) (i' := 3) (j' := 2) rfl rfl
  change E.d 3 2 = a.hom ≫ BT.d 1 0 ≫ b.inv at hd
  have hz := congrArg (fun d : BT.X 1 ⟶ BT.X 0 => a.hom ≫ d ≫ b.inv) (BT_d_zero 1 0)
  have hzero : a.hom ≫ (0 : BT.X 1 ⟶ BT.X 0) ≫ b.inv = 0 :=
    (congrArg (fun f : BT.X 1 ⟶ E.X 2 => a.hom ≫ f) (zero_comp (f := b.inv))).trans
      (comp_zero (f := a.hom))
  exact hd.trans (hz.trans hzero)

private def recover (W : Bic) (p q n : ℕ) (_h : p + q = n)
    (a : (W.X p).X q ≅ Z) : (W.total down).X n ⟶ Z :=
  W.totalDesc (c₁₂ := down) (fun i j hij =>
    if hi : i = p then
      if hj : j = q then eqToHom (by subst i; subst j; rfl) ≫ a.hom else 0
    else 0)

private lemma recover_component (W : Bic) (p q n : ℕ) (h : p + q = n)
    (a : (W.X p).X q ≅ Z) :
    a.inv ≫ W.ιTotal down p q n h ≫ recover W p q n h a = 𝟙 Z := by
  dsimp only [recover]
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
  exact a.inv_hom_id

-- The source is created in its actual cell before a quotient or comparison is used.
private lemma next_two_one : down.next 2 = 1 := down.next_eq' (by rfl : down.Rel 2 1)

private def generator : Z ⟶ T.X 2 := cellIso.inv ≫ K.ιTotal down 2 0 2 rfl
private def rawMap : S ⟶ T :=
  HomologicalComplex.mkHomFromSingle generator (by
    intro j hj
    rw [T_d_zero, comp_zero])

private def sourceCycle : Z ⟶ T.cycles 2 :=
  T.liftCycles generator 1 next_two_one (by rw [T_d_zero, comp_zero])
private def sourceClass : Z ⟶ T.homology 2 := sourceCycle ≫ T.homologyπ 2
private def quotientCycle : Z ⟶ Q.cycles 2 :=
  Q.liftCycles (generator ≫ π.f 2) 1 next_two_one (by
    rw [Category.assoc, π.comm 2 1, T_d_zero, zero_comp, comp_zero])
private def quotientClass : Z ⟶ Q.homology 2 := quotientCycle ≫ Q.homologyπ 2

private abbrev inputCycle : Z ⟶ S.cycles 2 :=
  (HomologicalComplex.singleObjCyclesSelfIso down 2 Z).inv
private def inputClass : Z ⟶ S.homology 2 := inputCycle ≫ S.homologyπ 2
private abbrev inputChart : S.homology 2 ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso down 2 Z

private lemma input_coordinate : inputClass ≫ inputChart.hom = 𝟙 Z := by
  rw [inputClass, Category.assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact Iso.inv_hom_id _

private lemma sourceCycle_map : inputCycle ≫ HomologicalComplex.cyclesMap rawMap 2 =
    sourceCycle := by
  apply (cancel_mono (T.iCycles 2)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
  rw [rawMap, HomologicalComplex.mkHomFromSingle_f]
  rw [Iso.inv_hom_id_assoc]
  exact (T.liftCycles_i generator 1 next_two_one (by rw [T_d_zero, comp_zero])).symm

private lemma sourceClass_map : sourceClass =
    inputClass ≫ HomologicalComplex.homologyMap rawMap 2 := by
  rw [inputClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, sourceCycle_map]
  rfl

private lemma quotientClass_map : quotientClass =
    sourceClass ≫ HomologicalComplex.homologyMap π 2 := by
  have hc : sourceCycle ≫ HomologicalComplex.cyclesMap π 2 = quotientCycle :=
    T.liftCycles_comp_cyclesMap generator 1 next_two_one (by rw [T_d_zero, comp_zero]) π
  rw [sourceClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, hc]
  rfl

private abbrev comparison : Q ≅ E :=
  (firstTwoColumnCokernelTailNatIso (C := C)).app K

-- The target detector uses the native retained component, not an inverse-chosen class.
private def targetGenerator : Z ⟶ E.X 2 :=
  restrictedCellIso.inv ≫ B.ιTotal down 0 0 0 rfl ≫ (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv
private def targetRecover : E.X 2 ⟶ Z :=
  (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).hom ≫ recover B 0 0 0 rfl restrictedCellIso

private lemma target_generator_recover : targetGenerator ≫ targetRecover = 𝟙 Z := by
  rw [targetGenerator, targetRecover]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  exact recover_component B 0 0 0 rfl restrictedCellIso

private def targetMap : S ⟶ E :=
  HomologicalComplex.mkHomFromSingle targetGenerator (by
    intro j hj
    have hj' : j = 1 := by change j + 1 = 2 at hj; omega
    subst j
    have hd : E.d 2 1 = 0 := (E_zero 1 (by decide)).eq_of_tgt _ _
    rw [hd, comp_zero])

private def targetDetector : E ⟶ S :=
  HomologicalComplex.mkHomToSingle targetRecover (by
    intro i hi
    have hi' : i = 3 := by change 2 + 1 = i at hi; omega
    subst i
    change E.d 3 2 ≫ targetRecover = 0
    exact (congrArg (fun d : E.X 3 ⟶ E.X 2 => d ≫ targetRecover) E_d_three_two).trans
      (zero_comp (f := targetRecover)))

private lemma targetMap_detector : targetMap ≫ targetDetector = 𝟙 S := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 2
  · subst n
    simp only [HomologicalComplex.comp_f, targetMap, targetDetector,
      HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.id_f]
    calc
      _ = (HomologicalComplex.singleObjXSelf down 2 Z).hom ≫
          (targetGenerator ≫ targetRecover) ≫
            (HomologicalComplex.singleObjXSelf down 2 Z).inv := by
              simp only [Category.assoc]
      _ = 𝟙 _ := by rw [target_generator_recover, Category.id_comp, Iso.hom_inv_id]
  · exact (HomologicalComplex.isZero_single_obj_X down 2 Z n hn).eq_of_src _ _

private lemma even_component : (evenOuterExtensionTotalIso B 1).hom.f 2 =
    (outerExtensionTotalXIso B 2 2 0 rfl).hom ≫ (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv := by
  rfl

private lemma projection_comparison_generator :
    generator ≫ π.f 2 ≫ comparison.hom.f 2 = targetGenerator := by
  have hp := HomologicalComplex.congr_hom (firstTwoColumnCokernelTailNatIso_π K) 2
  change π.f 2 ≫ comparison.hom.f 2 =
    (total.map (HomologicalComplex.natTailProjection K 2) down).f 2 ≫
      (evenOuterExtensionTotalIso B 1).hom.f 2 at hp
  have he := outerExtensionTotalXIso_hom_ι B 2 2 0 0 0 rfl rfl
  have hc : ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
      HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl ≫
        (evenOuterExtensionTotalIso B 1).hom.f 2 =
        (K.restrictionXIso e₂ (i := 0) (i' := 2) rfl).inv.f 0 ≫ B.ιTotal down 0 0 0 rfl ≫
          (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv := by
    rw [HomologicalComplex.natTailProjection_f K 2 0 2 rfl,
      HomologicalComplex.comp_f, even_component]
    calc
      _ = (K.restrictionXIso e₂ (i := 0) (i' := 2) rfl).inv.f 0 ≫
          ((B.extendXIso e₂ (i := 0) (i' := 2) rfl).inv.f 0 ≫
            HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl ≫
              (outerExtensionTotalXIso B 2 2 0 rfl).hom) ≫
                (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv := by simp only [Category.assoc]
      _ = _ := congrArg
        (fun f => (K.restrictionXIso e₂ (i := 0) (i' := 2) rfl).inv.f 0 ≫ f ≫
          (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv) he
  have hm : K.ιTotal down 2 0 2 rfl ≫
      (total.map (HomologicalComplex.natTailProjection K 2) down).f 2 =
        ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
          HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl :=
    HomologicalComplex₂.ιTotal_map (K := K) (L := K.stupidTrunc e₂)
      (φ := HomologicalComplex.natTailProjection K 2) (c₁₂ := down) 2 0 2 rfl
  calc
    _ = cellIso.inv ≫
        (K.ιTotal down 2 0 2 rfl ≫
          (total.map (HomologicalComplex.natTailProjection K 2) down).f 2) ≫
            (evenOuterExtensionTotalIso B 1).hom.f 2 := by
      change (cellIso.inv ≫ K.ιTotal down 2 0 2 rfl) ≫ π.f 2 ≫ comparison.hom.f 2 = _
      exact (Category.assoc cellIso.inv (K.ιTotal down 2 0 2 rfl)
        (π.f 2 ≫ comparison.hom.f 2)).trans
          ((congrArg (fun f : T.X 2 ⟶ E.X 2 =>
            cellIso.inv ≫ K.ιTotal down 2 0 2 rfl ≫ f) hp).trans
              (congrArg (fun f : (K.X 2).X 0 ⟶ E.X 2 => cellIso.inv ≫ f)
                (Category.assoc (K.ιTotal down 2 0 2 rfl)
                  ((total.map (HomologicalComplex.natTailProjection K 2) down).f 2)
                  ((evenOuterExtensionTotalIso B 1).hom.f 2)).symm))
    _ = cellIso.inv ≫
        ((((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
          HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl)) ≫
            (evenOuterExtensionTotalIso B 1).hom.f 2 :=
      congrArg (fun f => cellIso.inv ≫ f ≫
        (evenOuterExtensionTotalIso B 1).hom.f 2) hm
    _ = cellIso.inv ≫
        (((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
          HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl ≫
            (evenOuterExtensionTotalIso B 1).hom.f 2) := by simp only [Category.assoc]
    _ = targetGenerator := by
      rw [hc]
      change _ = (cellIso.inv ≫ (K.restrictionXIso e₂ (i := 0) (i' := 2) rfl).inv.f 0) ≫
        B.ιTotal down 0 0 0 rfl ≫ (BT.extendXIso e₂ (i := 0) (i' := 2) rfl).inv
      simp only [Category.assoc]

private lemma partial_projection_generator :
    generator ≫ π.f 2 ≫ (K.partialTotalCokernelTailIso 1).hom.f 2 =
      cellIso.inv ≫ ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
        HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl := by
  have hp : π ≫ (K.partialTotalCokernelTailIso 1).hom =
      (partialTotalTailProjectionNatTrans (C := C) 1).app K :=
    congrArg (fun η : totalFunctor C down down down ⟶ outerTailTotalFunctor (C := C) 2 =>
      η.app K) (partialTotalCokernelπ_comp_tailNatIso (C := C) 1)
  have hf := HomologicalComplex.congr_hom hp 2
  change π.f 2 ≫ (K.partialTotalCokernelTailIso 1).hom.f 2 =
    (total.map (HomologicalComplex.natTailProjection K 2) down).f 2 at hf
  have hm : K.ιTotal down 2 0 2 rfl ≫
      (total.map (HomologicalComplex.natTailProjection K 2) down).f 2 =
        ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
          HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl :=
    HomologicalComplex₂.ιTotal_map (K := K) (L := K.stupidTrunc e₂)
      (φ := HomologicalComplex.natTailProjection K 2) (c₁₂ := down) 2 0 2 rfl
  calc
    _ = cellIso.inv ≫ (K.ιTotal down 2 0 2 rfl ≫
        (total.map (HomologicalComplex.natTailProjection K 2) down).f 2) := by
      change (cellIso.inv ≫ K.ιTotal down 2 0 2 rfl) ≫ π.f 2 ≫
        (K.partialTotalCokernelTailIso 1).hom.f 2 = _
      exact (Category.assoc cellIso.inv (K.ιTotal down 2 0 2 rfl)
        (π.f 2 ≫ (K.partialTotalCokernelTailIso 1).hom.f 2)).trans
          (congrArg (fun f : T.X 2 ⟶ (HomologicalComplex₂.total (K.stupidTrunc e₂) down).X 2 =>
            cellIso.inv ≫ K.ιTotal down 2 0 2 rfl ≫ f) hf)
    _ = _ := congrArg (fun f => cellIso.inv ≫ f) hm

private lemma raw_comparison_map : rawMap ≫ π ≫ comparison.hom = targetMap := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 2
  · subst n
    simp only [HomologicalComplex.comp_f, rawMap, targetMap,
      HomologicalComplex.mkHomFromSingle_f]
    simpa only [Category.assoc] using congrArg
      (fun f => (HomologicalComplex.singleObjXSelf down 2 Z).hom ≫ f)
      projection_comparison_generator
  · exact (HomologicalComplex.isZero_single_obj_X down 2 Z n hn).eq_of_src _ _

private abbrev homologyComparison : Q.homology 2 ≅ E.homology 2 :=
  (firstTwoColumnCokernelTailHomologyNatIso (C := C) 2).app K
private def targetHomologyDetector : E.homology 2 ⟶ Z :=
  HomologicalComplex.homologyMap targetDetector 2 ≫ inputChart.hom

private lemma quotient_coordinate :
    quotientClass ≫ homologyComparison.hom ≫ targetHomologyDetector = 𝟙 Z := by
  rw [quotientClass_map, sourceClass_map, targetHomologyDetector]
  change inputClass ≫ HomologicalComplex.homologyMap rawMap 2 ≫
    HomologicalComplex.homologyMap π 2 ≫ HomologicalComplex.homologyMap comparison.hom 2 ≫
      HomologicalComplex.homologyMap targetDetector 2 ≫ inputChart.hom = _
  have hm : HomologicalComplex.homologyMap (rawMap ≫ π ≫ comparison.hom) 2 =
      HomologicalComplex.homologyMap rawMap 2 ≫ HomologicalComplex.homologyMap π 2 ≫
        HomologicalComplex.homologyMap comparison.hom 2 := by
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  calc
    _ = inputClass ≫ HomologicalComplex.homologyMap
        (rawMap ≫ π ≫ comparison.hom) 2 ≫
          HomologicalComplex.homologyMap targetDetector 2 ≫ inputChart.hom := by
      rw [hm]
      simp only [Category.assoc]
    _ = inputClass ≫ HomologicalComplex.homologyMap
        (targetMap ≫ targetDetector) 2 ≫ inputChart.hom := by
      rw [raw_comparison_map, HomologicalComplex.homologyMap_comp]
      simp only [Category.assoc]
    _ = 𝟙 Z := by
      rw [targetMap_detector, HomologicalComplex.homologyMap_id]
      simpa only [Category.id_comp] using input_coordinate

private abbrev triple : K ⟶ K := (3 : ℕ) • 𝟙 K

private lemma quotient_coefficient : quotientFunctor.map triple = (3 : ℕ) • 𝟙 Q := by
  have ht : (totalFunctor C down down down).map triple = (3 : ℕ) • 𝟙 T := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex₂.total.hom_ext (K := K)
    intro i j hij
    change K.ιTotal down i j n hij ≫ (total.map triple down).f n =
      K.ιTotal down i j n hij ≫ ((3 : ℕ) • 𝟙 T).f n
    simp only [HomologicalComplex₂.ιTotal_map, triple,
      HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
      Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  let : Epi π := by
    change Epi (cokernel.π (K.partialTotalι 1))
    have hπ := Cofork.IsColimit.epi (cokernelIsCokernel (K.partialTotalι 1))
    change Epi (cokernel.π (K.partialTotalι 1)) at hπ
    exact hπ
  apply (cancel_epi π).1
  have hn := ((partialTotalCokernelπ (A := C) 1).naturality triple).symm
  change π ≫ quotientFunctor.map triple = (total.map triple down) ≫ π at hn
  change total.map triple down = (3 : ℕ) • 𝟙 T at ht
  have hh := congrArg (fun f : T ⟶ T => f ≫ π) ht
  have hs : ((3 : ℕ) • 𝟙 T) ≫ π = π ≫ ((3 : ℕ) • 𝟙 Q) :=
    (Preadditive.nsmul_comp (𝟙 T) π (3 : ℕ)).trans
      ((congrArg (fun f : T ⟶ Q => (3 : ℕ) • f) (Category.id_comp π)).trans
        ((Preadditive.comp_nsmul π (𝟙 Q) (3 : ℕ)).trans
          (congrArg (fun f : T ⟶ Q => (3 : ℕ) • f) (Category.comp_id π))).symm)
  exact eq_of_heq ((heq_of_eq hn).trans ((heq_of_eq hh).trans (heq_of_eq hs)))

private lemma homology_coefficient :
    HomologicalComplex.homologyMap (quotientFunctor.map triple) 2 =
      (3 : ℕ) • 𝟙 (Q.homology 2) := by
  have h := (homologyFunctor C down 2).map_nsmul (f := 𝟙 Q) (n := (3 : ℕ))
  have hi := (homologyFunctor C down 2).map_id Q
  have hc := congrArg (fun f : Q ⟶ Q => HomologicalComplex.homologyMap f 2)
    quotient_coefficient
  exact hc.trans (h.trans (congrArg (fun f => (3 : ℕ) • f) hi))

private lemma triple_coordinate :
    quotientClass ≫ HomologicalComplex.homologyMap (quotientFunctor.map triple) 2 ≫
      homologyComparison.hom ≫ targetHomologyDetector = (3 : ℕ) • 𝟙 Z := by
  have hm := congrArg (fun f : Q.homology 2 ⟶ Q.homology 2 =>
    quotientClass ≫ f ≫ homologyComparison.hom ≫ targetHomologyDetector) homology_coefficient
  have hi : quotientClass ≫ ((3 : ℕ) • 𝟙 (Q.homology 2)) = (3 : ℕ) • quotientClass :=
    (Preadditive.comp_nsmul quotientClass (𝟙 (Q.homology 2)) (3 : ℕ)).trans
      (congrArg (fun f : Z ⟶ Q.homology 2 => (3 : ℕ) • f) (Category.comp_id quotientClass))
  exact hm.trans ((Category.assoc quotientClass ((3 : ℕ) • 𝟙 (Q.homology 2))
    (homologyComparison.hom ≫ targetHomologyDetector)).symm.trans
      ((congrArg (fun f : Z ⟶ Q.homology 2 =>
        f ≫ homologyComparison.hom ≫ targetHomologyDetector) hi).trans
          ((Preadditive.nsmul_comp quotientClass
            (homologyComparison.hom ≫ targetHomologyDetector) (3 : ℕ)).trans
              (congrArg (fun f : Z ⟶ Z => (3 : ℕ) • f) quotient_coordinate))))

-- These are real leading zeros, not a shift of the homology functor's degree.
example : IsZero (E.X 0) := E_zero 0 (by decide)
example : IsZero (E.X 1) := E_zero 1 (by decide)
example (n : ℕ) : E.X (n + 2) ≅ BT.X n := BT.extendXIso e₂ rfl
example : IsZero (E.homology 0) := by
  rw [← E.exactAt_iff_isZero_homology 0]
  exact ShortComplex.exact_of_isZero_X₂ (E.sc 0) (E_zero 0 (by decide))

example : generator ≫ π.f 2 ≫ (K.partialTotalCokernelTailIso 1).hom.f 2 =
    cellIso.inv ≫ ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
      HomologicalComplex₂.ιTotal (B.extend e₂) down 2 0 2 rfl := partial_projection_generator
example : generator ≫ π.f 2 ≫ comparison.hom.f 2 = targetGenerator :=
  projection_comparison_generator
example : targetGenerator ≫ targetRecover = 𝟙 Z := target_generator_recover
example : (quotientClass ≫ homologyComparison.hom ≫ targetHomologyDetector).hom (1 : ℤ) = 1 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) quotient_coordinate

example : quotientClass ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) quotient_coordinate
  rw [h, zero_comp] at hv
  change (0 : ℤ) = 1 at hv
  exact zero_ne_one hv

example : quotientClass ≫ homologyComparison.hom ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) quotient_coordinate
  rw [← Category.assoc, h, zero_comp] at hv
  change (0 : ℤ) = 1 at hv
  exact zero_ne_one hv

example : (homologyComparison.hom ≫
    (outerRestrictedTotalExtendFunctor (C := C) 2 ⋙ homologyFunctor C down 2).map triple) =
      (quotientFunctor ⋙ homologyFunctor C down 2).map triple ≫ homologyComparison.hom :=
  ((firstTwoColumnCokernelTailHomologyNatIso (C := C) 2).hom.naturality triple).symm

example :
    (quotientClass ≫ HomologicalComplex.homologyMap (quotientFunctor.map triple) 2 ≫
      homologyComparison.hom ≫ targetHomologyDetector).hom (1 : ℤ) = 3 := by
  rw [triple_coordinate]
  change (3 : ℤ) = 3
  rfl

example :
    (quotientClass ≫ HomologicalComplex.homologyMap (quotientFunctor.map triple) 2 ≫
      homologyComparison.hom ≫ targetHomologyDetector).hom (1 : ℤ) ≠ 1 := by
  rw [triple_coordinate]
  change (3 : ℤ) ≠ 1
  norm_num

end PartialTotalFocusedCoordinateClients.RetainedTail

end

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Limits HomologicalComplex₂
open CategoryTheory.SpectralSequence.IncreasingHomological
open scoped ZeroObject

namespace PartialTotalFocusedCoordinateClients.Survivors

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

private abbrev cells : ℕ → C
  | 0 => Z
  | _ + 1 => 0

private abbrev row : ChainComplex C ℕ :=
  ChainComplex.of cells (fun _ => 0) (by intro n; simp)

private abbrev rows : ℕ → ChainComplex C ℕ
  | 0 => row
  | _ + 1 => 0

private abbrev K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of rows (fun _ => 0) (by intro n; simp)

private abbrev core := CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local instance : K.partialTotalSpectralObject.HasSpectralSequence core := by infer_instance
private abbrev E := K.partialTotalSpectralObject.spectralSequence core
private abbrev P1 := E.page (1 : ℤ)
private abbrev P2 := E.page (2 : ℤ)
private abbrev P3 := E.page (3 : ℤ)

private lemma row_d_zero (i j : ℕ) : row.d i j = 0 := by
  change ChainComplex.of.d cells (fun _ => 0) i j = 0
  unfold ChainComplex.of.d
  split_ifs <;> simp only [CategoryTheory.Limits.comp_zero]

private def rawClass (S : ShortComplex C) (j : Z ⟶ S.X₂) (hj : j ≫ S.g = 0) :
    Z ⟶ S.homology := S.liftCycles j hj ≫ S.homologyπ

private def coordinate (S : ShortComplex C) (v : S.X₂ ⟶ Z) (hf : S.f = 0) :
    S.homology ⟶ Z := S.descHomology (S.iCycles ≫ v) (by
      rw [← Category.assoc, S.toCycles_i, hf, zero_comp])

private lemma rawClass_coordinate (S : ShortComplex C) (j : Z ⟶ S.X₂)
    (hj : j ≫ S.g = 0) (v : S.X₂ ⟶ Z) (hf : S.f = 0) :
    rawClass S j hj ≫ coordinate S v hf = j ≫ v := by
  dsimp only [rawClass, coordinate]
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc,
    ShortComplex.liftCycles_i]

private lemma row_cycle : (𝟙 Z) ≫ (row.sc 0).g = 0 := by
  rw [show (row.sc 0).g = 0 from row_d_zero _ _, comp_zero]

private abbrev rowInput : Z ⟶ row.homology 0 :=
  rawClass (row.sc 0) (𝟙 Z) row_cycle

private abbrev rowRecover : row.homology 0 ⟶ Z :=
  coordinate (row.sc 0) (𝟙 Z) (row_d_zero _ _)

private lemma rowInput_recover : rowInput ≫ rowRecover = 𝟙 Z := by
  simpa only [Category.id_comp] using
    rawClass_coordinate (row.sc 0) (𝟙 Z) row_cycle (𝟙 Z) (row_d_zero _ _)

private abbrev firstCoordinate (p q : ℕ) : P1.X (p, q) ≅ (K.X p).homology q :=
  K.partialTotalSpectralSequenceFirstPageRowIso p q ≪≫ K.totalRowHomologyIso p q

private abbrev input1 : Z ⟶ P1.X (0, 0) := rowInput ≫ (firstCoordinate 0 0).inv
private abbrev recover1 : P1.X (0, 0) ⟶ Z := (firstCoordinate 0 0).hom ≫ rowRecover

private lemma input1_recover : input1 ≫ recover1 = 𝟙 Z := by
  dsimp only [input1, recover1]
  rw [Category.assoc, Iso.inv_hom_id_assoc, rowInput_recover]

private lemma first_high_zero (p q : ℕ) (hp : 1 ≤ p) : IsZero (P1.X (p, q)) := by
  cases p with
  | zero => omega
  | succ p =>
    have hX : IsZero ((K.X (p + 1)).X q) := by
      change IsZero (((0 : ChainComplex C ℕ)).X q)
      exact (HomologicalComplex.eval C (ComplexShape.down ℕ) q).map_isZero
        (isZero_zero _)
    have hH : IsZero ((K.X (p + 1)).homology q) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (S := (K.X (p + 1)).sc q) hX
    exact IsZero.of_iso hH (firstCoordinate (p + 1) q)

private lemma first_outgoing_zero (pq : ℕ × ℕ) : P1.d (0, 0) pq = 0 :=
  K.partialTotalSpectralSequenceFirstPage_d_zero 0 pq

private lemma first_incoming_zero (pq : ℕ × ℕ) : P1.d pq (0, 0) = 0 := by
  by_cases hrel : (ComplexShape.spectralSequenceNat ⟨-1, 0⟩).Rel pq (0, 0)
  · have hp : 1 ≤ pq.1 := by
      simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
      omega
    exact (first_high_zero pq.1 pq.2 hp).eq_of_src _ _
  · exact P1.shape pq (0, 0) hrel

private abbrev sc1 := P1.sc (0, 0)
private lemma input1_cycle : input1 ≫ sc1.g = 0 := by
  rw [show sc1.g = 0 from first_outgoing_zero _, comp_zero]
private lemma sc1_f_zero : sc1.f = 0 := first_incoming_zero _
private abbrev next12 := E.iso 1 2 (0, 0) (hrr' := by decide) (hr := by decide)

private abbrev input2 : Z ⟶ P2.X (0, 0) :=
  rawClass sc1 input1 input1_cycle ≫ next12.hom
private abbrev recover2 : P2.X (0, 0) ⟶ Z :=
  next12.inv ≫ coordinate sc1 recover1 sc1_f_zero

private lemma input2_recover : input2 ≫ recover2 = 𝟙 Z := by
  dsimp only [input2, recover2]
  rw [Category.assoc, Iso.hom_inv_id_assoc, rawClass_coordinate, input1_recover]

private lemma twoColumn : IsTwoColumnAtTwo E := by
  intro p q hp
  have hH : IsZero (P1.homology (p, q)) :=
    ShortComplex.isZero_homology_of_isZero_X₂ (S := P1.sc (p, q))
      (first_high_zero p q (by omega))
  exact IsZero.of_iso hH
    (E.iso 1 2 (p, q) (hrr' := by decide) (hr := by decide)).symm

private lemma second_outgoing_zero (pq : ℕ × ℕ) : P2.d (0, 0) pq = 0 := by
  apply P2.shape
  intro hrel
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
  omega

private lemma second_incoming_zero (pq : ℕ × ℕ) : P2.d pq (0, 0) = 0 := by
  by_cases hrel : (ComplexShape.spectralSequenceNat ⟨-2, 1⟩).Rel pq (0, 0)
  · have hp : 2 ≤ pq.1 := by
      simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
      omega
    exact (twoColumn pq.1 pq.2 hp).eq_of_src _ _
  · exact P2.shape pq (0, 0) hrel

private abbrev sc2 := P2.sc (0, 0)
private lemma input2_cycle : input2 ≫ sc2.g = 0 := by
  rw [show sc2.g = 0 from second_outgoing_zero _, comp_zero]
private lemma sc2_f_zero : sc2.f = 0 := second_incoming_zero _
private abbrev next23 := E.iso 2 3 (0, 0) (hrr' := by decide) (hr := by decide)

private abbrev input3 : Z ⟶ P3.X (0, 0) :=
  rawClass sc2 input2 input2_cycle ≫ next23.hom
private abbrev recover3 : P3.X (0, 0) ⟶ Z :=
  next23.inv ≫ coordinate sc2 recover2 sc2_f_zero

private lemma input3_recover : input3 ≫ recover3 = 𝟙 Z := by
  dsimp only [input3, recover3]
  rw [Category.assoc, Iso.hom_inv_id_assoc, rawClass_coordinate, input2_recover]

private lemma unit2_value : recover2.hom (input2.hom (1 : ℤ)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) input2_recover
  change recover2.hom (input2.hom (1 : ℤ)) = 1 at h
  exact h

private lemma unit2_ne_zero : input2.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hv := unit2_value
  rw [h, map_zero] at hv
  exact zero_ne_one hv

private lemma unit3_value : recover3.hom (input3.hom (1 : ℤ)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) input3_recover
  change recover3.hom (input3.hom (1 : ℤ)) = 1 at h
  exact h

private lemma unit3_ne_zero : input3.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hv := unit3_value
  rw [h, map_zero] at hv
  exact zero_ne_one hv

private lemma comparison_base_hom :
    (twoColumn.pageTwoToPageIso 0 0 0 (by decide)).hom = 𝟙 (P2.X (0, 0)) := by
  simp only [IsTwoColumnAtTwo.pageTwoToPageIso_zero, SpectralSequence.pageXIsoOfEq,
    eqToIso_refl, Iso.refl_hom]

private lemma comparison_succ_hom :
    (twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom =
      (twoColumn.pageSuccIso 0 0 0 (by decide)).hom := by
  rw [IsTwoColumnAtTwo.pageTwoToPageIso_succ, Iso.trans_hom,
    comparison_base_hom, Category.id_comp]

private abbrev cycles2Iso :=
  P2.iCyclesIso (0, 0)
    ((ComplexShape.spectralSequenceNat ⟨-2, 1⟩).next (0, 0)) rfl
    (second_outgoing_zero _)

private lemma input2_lift : input2 ≫ cycles2Iso.inv = sc2.liftCycles input2 input2_cycle := by
  apply (cancel_mono (P2.iCycles (0, 0))).1
  change (input2 ≫ cycles2Iso.inv) ≫ cycles2Iso.hom =
    sc2.liftCycles input2 input2_cycle ≫ sc2.iCycles
  calc
    _ = input2 := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := (sc2.liftCycles_i input2 input2_cycle).symm

private lemma comparison_succ_input :
    input2 ≫ (twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom = input3 := by
  rw [comparison_succ_hom]
  change input2 ≫ ((cycles2Iso.inv ≫ sc2.homologyπ) ≫ next23.hom) = input3
  have h := congrArg
    (fun f : Z ⟶ sc2.cycles => f ≫ sc2.homologyπ ≫ next23.hom) input2_lift
  simpa only [input3, rawClass, Category.assoc] using h

-- The base comparison preserves the independently formed nonzero integer class.
example :
    recover2.hom
        ((twoColumn.pageTwoToPageIso 0 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ))) = 1 ∧
      (twoColumn.pageTwoToPageIso 0 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ)) ≠ 0 := by
  rw [comparison_base_hom]
  change recover2.hom (input2.hom (1 : ℤ)) = 1 ∧ input2.hom (1 : ℤ) ≠ 0
  exact ⟨unit2_value, unit2_ne_zero⟩

-- The successor comparison reaches the native third-page cycle class, whose decoder reads one.
example :
    (twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ)) =
        input3.hom (1 : ℤ) ∧
      recover3.hom
          ((twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ))) = 1 ∧
        (twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ)) ≠ 0 := by
  have h := congrArg (fun f : Z ⟶ P3.X (0, 0) => f.hom (1 : ℤ)) comparison_succ_input
  change (twoColumn.pageTwoToPageIso 1 0 0 (by decide)).hom.hom (input2.hom (1 : ℤ)) =
    input3.hom (1 : ℤ) at h
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    exact unit3_value
  · rw [h]
    exact unit3_ne_zero

end PartialTotalFocusedCoordinateClients.Survivors

end
