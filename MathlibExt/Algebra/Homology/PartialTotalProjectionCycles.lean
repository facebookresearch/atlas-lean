/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalHorizontalProjection
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.PartialTotalStageRowNaturality

/-!
# The actual horizontal projection on original cycle classes

In total degree `p`, the horizontal projection kills every positive
vertical-degree cell and retains the original quotient of the last row
in vertical degree zero. Native signed-row and homology comparisons
identify this map on cycles with the original row-homology quotient.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

/-- Retained original cell coordinates determine a morphism from one partial-total degree. -/
lemma partialTotal_degree_hom_ext (p n : ℕ) {Y : C} {f g : (B.partialTotal p).X n ⟶ Y}
    (h : ∀ (i : Fin (p + 1)) (j : ℕ) (hn : i.val + j = n),
      B.partialTotalComponent p i j n hn ≫ f = B.partialTotalComponent p i j n hn ≫ g) : f = g := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  by_cases hi : i < p + 1
  · let i' : Fin (p + 1) := ⟨i, hi⟩
    let e := ComplexShape.embeddingDownNatInitialSegment p
    have hi' : e.f i' = i := rfl
    apply (cancel_epi ((B.stupidTruncXIso e hi').inv.f j)).1
    have hc := h i' j hij
    unfold partialTotalComponent at hc
    dsimp only at hc
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] using hc
  · have hz : IsZero (((B.firstStupidTrunc p).X i).X j) := by
      apply (HomologicalComplex.eval C (.down ℕ) j).map_isZero
      apply B.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment p)
      intro a ha
      change a.val = i at ha
      omega
    exact hz.eq_of_src _ _

/-- The original homology-zero projection is the native cycle projection on the original degree-zero cycles. -/
@[reassoc]
lemma iCycles_comp_zeroHomologyProjection (K : ChainComplex C ℕ) :
    K.iCycles 0 ≫ zeroHomologyProjection K = K.homologyπ 0 := by
  apply (cancel_mono (ChainComplex.isoHomologyι₀ K).hom).1
  simp only [zeroHomologyProjection, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (K.homology_π_ι 0).symm

/-- The actual signed-row homology coordinate retains the original vertical-degree-zero cycle class. -/
@[reassoc]
lemma totalRowHomologyIso_zero_cycles (p : ℕ) :
    (B.totalRow p).homologyπ p ≫ (B.totalRowHomologyIso p 0).hom =
      (B.totalRow p).iCycles p ≫ (B.totalRowXIso p 0 p (Nat.add_zero p)).hom ≫
        zeroHomologyProjection (B.X p) := by
  let e := ComplexShape.embeddingDown'Add 1 p
  have hshift : e.f 0 = p := by change 0 + p = p; omega
  have hπ : (B.totalRow p).homologyπ p ≫
      ((B.signedRow p).extendHomologyIso e hshift).hom =
    ((B.signedRow p).extendCyclesIso e hshift).hom ≫ (B.signedRow p).homologyπ 0 :=
    HomologicalComplex.homologyπ_extendHomologyIso_hom (K := B.signedRow p) (e := e) (hj' := hshift)
  have hcycles : HomologicalComplex.cyclesMap (B.signedRowIso p).hom 0 ≫ (B.X p).iCycles 0 =
      (B.signedRow p).iCycles 0 := by
    rw [HomologicalComplex.cyclesMap_i, B.signedRowIso_hom_f]
    simp only [pow_zero, one_smul, Category.comp_id]
  have hext : ((B.signedRow p).extendCyclesIso e hshift).hom ≫ (B.signedRow p).iCycles 0 =
      (B.totalRow p).iCycles p ≫ (B.totalRowXIso p 0 p (Nat.add_zero p)).hom :=
    HomologicalComplex.extendCyclesIso_hom_iCycles (K := B.signedRow p) (e := e) (hj' := hshift)
  simp only [totalRowHomologyIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
    Category.assoc]
  rw [reassoc_of% hπ, HomologicalComplex.homologyπ_naturality_assoc]
  rw [← iCycles_comp_zeroHomologyProjection (B.X p), reassoc_of% hcycles, hext]

/-- In total degree `p` the actual horizontal projection is the original row-zero quotient of the last retained row. -/
@[reassoc]
lemma partialTotal_horizontalProjection_f (p : ℕ) :
    (B.partialTotalι p).f p ≫ B.horizontalProjection.f p =
      (B.partialTotalRowQuotient p).f p ≫ (B.totalRowXIso p 0 p (Nat.add_zero p)).hom ≫
        zeroHomologyProjection (B.X p) := by
  apply B.partialTotal_degree_hom_ext p p
  intro i j hij
  simp only [Category.assoc]
  cases j with
  | zero =>
      have hi : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by omega)
      subst i
      rw [B.partialTotalComponent_comp_partialTotalι,
        B.horizontalProjection_on_zero_row,
        B.partialTotalComponent_comp_partialTotalRowQuotient]
      simp only [Iso.inv_hom_id_assoc]
  | succ j =>
      have hi : i.val ≠ p := by omega
      rw [B.partialTotalComponent_comp_partialTotalι,
        B.horizontalProjection_on_positive_row,
        B.partialTotalComponent_comp_partialTotalRowQuotient_eq_zero p i (j + 1) p hij hi]
      simp only [zero_comp]

/-- The original partial-total cycle class has the same image under the actual horizontal
chain projection and the native signed-row quotient followed by its degree-zero homology coordinate. -/
@[reassoc]
lemma partialTotal_projection_cycle_inclusion (p : ℕ) :
    HomologicalComplex.cyclesMap (B.partialTotalι p ≫ B.horizontalProjection) p ≫
        (B.verticalHomologyComplex 0).iCycles p =
      (B.partialTotal p).homologyπ p ≫
        HomologicalComplex.homologyMap (B.partialTotalRowQuotient p) p ≫
          (B.totalRowHomologyIso p 0).hom := by
  rw [HomologicalComplex.cyclesMap_i]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    B.totalRowHomologyIso_zero_cycles]
  rw [HomologicalComplex.cyclesMap_i_assoc]
  rw [HomologicalComplex.comp_f, B.partialTotal_horizontalProjection_f]
  simp only [Category.assoc]

end HomologicalComplex₂
