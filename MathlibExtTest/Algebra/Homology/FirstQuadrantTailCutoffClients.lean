/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

import MathlibExt.Algebra.Homology.FirstQuadrantCutoffTotal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero integral cochain tails and cutoff totals

The integral cochain has differential multiplication by two from degree zero to one.
Its adjacent-tail sequence retains the absolute degrees, with identity inclusion in
positive degrees and the degree-zero cutoff quotient. The sequence is degreewise split
but has no cochain section of that quotient. A coefficient map multiplies by three.

A bicomplex with this inner cochain and zero outer differential has a nonzero retained
cutoff branch in total degree two. The canonical total comparison recovers its unit
without shifting the inner cutoff degree.
-/

noncomputable section

open CategoryTheory Limits

namespace MathlibExtTest.FirstQuadrantTailCutoff

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shape := ComplexShape.up' (1 : ℕ)
private abbrev twice : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

private def K : HomologicalComplex C shape where
  X _ := Z
  d i j := if i = 0 ∧ j = 1 then twice else 0
  shape i j hij := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      exact False.elim (hij rfl)
    · simp [h]
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · have h' : ¬ (j = 0 ∧ k = 1) := by omega
      simp [h, h']
    · simp [h]

private def φ : K ⟶ K where
  f _ := (3 : ℤ) • 𝟙 Z
  comm' i j _ := by
    change ((3 : ℤ) • 𝟙 Z) ≫ (if i = 0 ∧ j = 1 then twice else 0) =
      (if i = 0 ∧ j = 1 then twice else 0) ≫ ((3 : ℤ) • 𝟙 Z)
    by_cases h : i = 0 ∧ j = 1
    · simp [h, twice, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    · simp [h]

private abbrev T0 := K.stupidTrunc (FirstQuadrantTail.tailEmbedding 0)
private abbrev T1 := K.stupidTrunc (FirstQuadrantTail.tailEmbedding 1)
private abbrev L0 := FirstQuadrantTail.cutoffLayer 0 K
private abbrev inclusion := FirstQuadrantTail.tailCompare K 0
private abbrev projection := FirstQuadrantTail.tailQuotient K 0

private def a0 : T0.X 0 ≅ Z := K.stupidTruncXIso _ (show
    (FirstQuadrantTail.tailEmbedding 0).f 0 = 0 by rfl)
private def a1 : T0.X 1 ≅ Z := K.stupidTruncXIso _ (show
    (FirstQuadrantTail.tailEmbedding 0).f 1 = 1 by rfl)
private def b1 : T1.X 1 ≅ Z := K.stupidTruncXIso _ (show
    (FirstQuadrantTail.tailEmbedding 1).f 0 = 1 by rfl)
private def c0 : L0.X 0 ≅ Z := HomologicalComplex.singleObjXSelf shape 0 Z

private lemma conjugate_iso {X Y A D : C} (e : X ≅ A) (f : Y ≅ D)
    (g : X ⟶ Y) (v : A ⟶ D) (w : g = e.hom ≫ v ≫ f.inv) :
    e.inv ≫ g ≫ f.hom = v := by
  rw [w]
  calc
    e.inv ≫ (e.hom ≫ v ≫ f.inv) ≫ f.hom =
        (e.inv ≫ e.hom) ≫ v ≫ (f.inv ≫ f.hom) := by simp only [Category.assoc]
    _ = v := by rw [e.inv_hom_id, f.inv_hom_id, Category.id_comp, Category.comp_id]

private lemma inclusion_coordinate : b1.inv ≫ inclusion.f 1 ≫ a1.hom = 𝟙 Z := by
  have hi : inclusion.f 1 = b1.hom ≫ a1.inv :=
    FirstQuadrantTail.tailCompare_f_eq (K := K) (r := 0) (i := 0) (q := 1) rfl rfl
  rw [hi]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma projection_coordinate : a0.inv ≫ projection.f 0 ≫ c0.hom = 𝟙 Z := by
  have hp : projection.f 0 = a0.hom ≫ c0.inv :=
    FirstQuadrantTail.quotientF_self (K := K) (r := 0)
  rw [hp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma tail_differential : a0.inv ≫ T0.d 0 1 ≫ a1.hom = twice := by
  have hd := HomologicalComplex.stupidTrunc_d_eq K (FirstQuadrantTail.tailEmbedding 0)
    (show (FirstQuadrantTail.tailEmbedding 0).f 0 = 0 by rfl)
    (show (FirstQuadrantTail.tailEmbedding 0).f 1 = 1 by rfl)
  change T0.d 0 1 = a0.hom ≫ twice ≫ a1.inv at hd
  exact conjugate_iso a0 a1 (T0.d 0 1) twice hd

example : (FirstQuadrantTail.tailCutShort K 0).ShortExact :=
  FirstQuadrantTail.tailCut_shortExact K 0

example : IsZero (T1.X 0) :=
  K.isZero_stupidTrunc_X _ 0 (by intro i; rw [FirstQuadrantTail.tailEmbedding_f]; omega)

example : inclusion.f 0 = 0 :=
  FirstQuadrantTail.tailCompare_f_eq_zero
    (by intro i; rw [FirstQuadrantTail.tailEmbedding_f]; omega)

example : projection.f 1 = 0 := by
  change FirstQuadrantTail.quotientF (C := C) K 0 1 = 0
  exact FirstQuadrantTail.quotientF_eq_zero (K := K) (r := 0) (q := 1) (by decide)

example : (b1.inv ≫ inclusion.f 1 ≫ a1.hom).hom (1 : ℤ) = 1 := by
  rw [inclusion_coordinate]
  rfl

example : (a0.inv ≫ projection.f 0 ≫ c0.hom).hom (1 : ℤ) = 1 := by
  rw [projection_coordinate]
  rfl

example : (a0.inv ≫ T0.d 0 1 ≫ a1.hom).hom (1 : ℤ) = 2 := by
  rw [tail_differential]
  rfl

example : inclusion ≫ projection = 0 := FirstQuadrantTail.tailCut_zero K 0

private lemma mapped_tail_coordinate : b1.inv ≫
    (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 1)).f 1 ≫
      b1.hom = (3 : ℤ) • 𝟙 Z := by
  have hm := HomologicalComplex.stupidTruncMap_f_eq φ
    (show (FirstQuadrantTail.tailEmbedding 1).f 0 = 1 by rfl)
  change (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 1)).f 1 =
    b1.hom ≫ ((3 : ℤ) • 𝟙 Z) ≫ b1.inv at hm
  exact conjugate_iso b1 b1 _ ((3 : ℤ) • 𝟙 Z) hm

example : (b1.inv ≫
    (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 1)).f 1 ≫
      b1.hom).hom (1 : ℤ) = 3 := by
  rw [mapped_tail_coordinate]
  rfl

example :
    (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 1)).f 1 ≫
        inclusion.f 1 = inclusion.f 1 ≫
      (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 0)).f 1 :=
  FirstQuadrantTail.tailCompare_naturality φ 0 1

example :
    (HomologicalComplex.stupidTruncMap φ (FirstQuadrantTail.tailEmbedding 0)).f 0 ≫
        projection.f 0 = projection.f 0 ≫
      ((HomologicalComplex.single C shape 0).map (φ.f 0)).f 0 :=
  FirstQuadrantTail.tailQuotient_naturality φ 0 0

private lemma no_cochain_section : ¬ ∃ s : L0 ⟶ T0, s ≫ projection = 𝟙 L0 := by
  rintro ⟨s, hs⟩
  let e := FirstQuadrantTail.quotientIso K 0
  have hp : projection.f 0 = e.hom := by
    change FirstQuadrantTail.quotientF (C := C) K 0 0 =
      (FirstQuadrantTail.quotientIso (C := C) K 0).hom
    exact FirstQuadrantTail.quotientF_self (K := K) (r := 0)
  have hs0 := HomologicalComplex.congr_hom hs 0
  have hs0' : s.f 0 ≫ e.hom = 𝟙 (L0.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp] using hs0
  have hsf : s.f 0 = e.inv :=
    (cancel_mono e.hom).mp (hs0'.trans e.inv_hom_id.symm)
  have hsd : s.f 0 ≫ T0.d 0 1 = 0 := by
    have hh := s.comm 0 1
    change s.f 0 ≫ T0.d 0 1 = (0 : L0.X 0 ⟶ L0.X 1) ≫ s.f 1 at hh
    have hz : (0 : L0.X 0 ⟶ L0.X 1) ≫ s.f 1 = 0 := zero_comp
    exact hh.trans hz
  have hzero := congrArg (fun f : L0.X 0 ⟶ T0.X 1 => c0.inv ≫ f ≫ a1.hom) hsd
  have htwo : twice = 0 := by
    rw [hsf] at hzero
    change c0.inv ≫ (c0.hom ≫ a0.inv) ≫ T0.d 0 1 ≫ a1.hom = _ at hzero
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, tail_differential,
      comp_zero, zero_comp] using hzero
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) htwo
  exact (by decide : (2 : ℤ) ≠ 0) hv

example : ¬ ∃ s : L0 ⟶ T0, s ≫ projection = 𝟙 L0 := no_cochain_section

private def B : HomologicalComplex₂ C shape shape where
  X _ := K
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev Cut := FirstQuadrantTail.outerCutoff B 1
private def sourceIso : (Cut.X 1).X 1 ≅ Z :=
  FirstQuadrantTail.outerCutoffTotalSingleSelfFinite B 1 1
private def branchIso :
    (FirstQuadrantTail.outerCutoffColumnExtFinite B 1).X 2 ≅ Z :=
  FirstQuadrantTail.outerCutoffColumnExtBranchFinite B 1 1 2 rfl
private def totalIso : (Cut.total (ComplexShape.up ℕ)).X 2 ≅ Z :=
  FirstQuadrantTail.outerCutoffTotalXIsoFinite B 1 2 ≪≫ branchIso

private lemma total_coordinate : sourceIso.inv ≫
    Cut.ιTotal (ComplexShape.up ℕ) 1 1 2 rfl ≫ totalIso.hom = 𝟙 Z := by
  let i : (Cut.X 1).X 1 ⟶ (Cut.total (ComplexShape.up ℕ)).X 2 :=
    Cut.ιTotal (ComplexShape.up ℕ) 1 1 2 rfl
  let e : (Cut.total (ComplexShape.up ℕ)).X 2 ≅
      (FirstQuadrantTail.outerCutoffColumnExtFinite B 1).X 2 :=
    FirstQuadrantTail.outerCutoffTotalXIsoFinite B 1 2
  have hc := FirstQuadrantTail.outerCutoffTotalXIsoHomIotaFinite B 1 1 rfl
  change i ≫ e.hom = sourceIso.hom ≫ branchIso.inv at hc
  have w : i ≫ e.hom = sourceIso.hom ≫ 𝟙 Z ≫ branchIso.inv :=
    hc.trans (congrArg (fun f => sourceIso.hom ≫ f) (Category.id_comp branchIso.inv).symm)
  have h := conjugate_iso sourceIso branchIso (i ≫ e.hom) (𝟙 Z) w
  change sourceIso.inv ≫ i ≫ (e.hom ≫ branchIso.hom) = 𝟙 Z
  calc
    _ = sourceIso.inv ≫ (i ≫ e.hom) ≫ branchIso.hom := by simp only [Category.assoc]
    _ = 𝟙 Z := h

example : (sourceIso.inv ≫ Cut.ιTotal (ComplexShape.up ℕ) 1 1 2 rfl ≫
    totalIso.hom).hom (1 : ℤ) = 1 := by
  rw [total_coordinate]
  rfl

example : (totalIso.inv ≫ totalIso.hom).hom (1 : ℤ) = 1 := by
  rw [totalIso.inv_hom_id]
  rfl

example : (FirstQuadrantTail.bicomplexTailCutShort B 0).ShortExact :=
  FirstQuadrantTail.bicomplexTailCut_shortExact B 0

end MathlibExtTest.FirstQuadrantTailCutoff
