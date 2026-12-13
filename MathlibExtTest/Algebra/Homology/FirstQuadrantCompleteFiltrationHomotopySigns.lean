/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationSpectralHomotopy
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero signed vertical homotopies at finite and complete cuts

The cells in horizontal columns zero and one are copies of ℚ in every
nonnegative vertical degree, and both differentials are zero. A vertical
homotopy loop raises vertical degree zero to one by the identity in both
columns. Its total component has coefficient +1 in column zero and −1 in
column one. The finite and completed restrictions retain these values at
the boundary column. The inputs and coordinate maps are formed from the
cell inclusions before applying any tested homotopy.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

namespace FirstQuadrantCompleteFiltrationHomotopySigns

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.down ℕ

private abbrev cells : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private abbrev row (A : C) : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => A) (fun _ => 0) (by intro n; simp)

private abbrev K : HomologicalComplex₂ C c c :=
  ChainComplex.of (fun p => row (cells p)) (fun _ => 0) (by intro n; simp)

private lemma row_d_zero (A : C) (i j : ℕ) : (row A).d i j = 0 := by
  simp [row, ChainComplex.of.d]

private lemma horizontal_d_zero (i j : ℕ) : K.d i j = 0 := by
  simp [K, ChainComplex.of.d]

private lemma flipped_level_d_zero (q p p' : ℕ) : (K.flip.X q).d p p' = 0 := by
  change (K.d p p').f q = 0
  rw [horizontal_d_zero, HomologicalComplex.zero_f]

private lemma flipped_d_zero (q q' : ℕ) : K.flip.d q q' = 0 := by
  apply HomologicalComplex.hom_ext
  intro p
  change (K.X p).d q q' = 0
  exact row_d_zero (cells p) q q'

private def bridge : K.flip.X 0 ⟶ K.flip.X 1 where
  f p := 𝟙 (cells p)
  comm' p p' _ := by
    erw [flipped_level_d_zero, flipped_level_d_zero, comp_zero, zero_comp]

private def verticalComponent (q q' : ℕ) : K.flip.X q ⟶ K.flip.X q' :=
  if h : q = 0 ∧ q' = 1 then
    eqToHom (congrArg K.flip.X h.1) ≫ bridge ≫ eqToHom (congrArg K.flip.X h.2.symm)
  else 0

private lemma verticalComponent_zero (q q' : ℕ) (hrel : ¬c.Rel q' q) :
    verticalComponent q q' = 0 := by
  by_cases h : q = 0 ∧ q' = 1
  · obtain ⟨rfl, rfl⟩ := h
    exact False.elim (hrel rfl)
  · simp only [verticalComponent, dite_eq_right h]

private lemma flip_zero : flipMap (0 : K ⟶ K) = 0 := by
  ext q p
  rfl

private def loop : _root_.Homotopy (flipMap (0 : K ⟶ K)) (flipMap (0 : K ⟶ K)) where
  hom := verticalComponent
  zero := verticalComponent_zero
  comm q := by
    simp only [flip_zero, HomologicalComplex.zero_f]
    simp [dNext, prevD, flipped_d_zero]

private lemma loop_cell (p : ℕ) : (loop.hom 0 1).f p = 𝟙 (cells p) := by
  simp [loop, verticalComponent, bridge] <;> rfl

private abbrev T := K.total c
private abbrev H := verticalTotalHomotopy loop

private def totalInput (p q n : ℕ) (hn : p + q = n) : cells p ⟶ T.X n :=
  K.ιTotal c p q n hn

private def totalCoordinate (p n : ℕ) : T.X n ⟶ cells p :=
  K.totalDesc (fun i _ _ => if hi : i = p then eqToHom (congrArg cells hi) else 0)

private lemma totalInput_coordinate (p q n : ℕ) (hn : p + q = n) :
    K.ιTotal c p q n hn ≫ totalCoordinate p n = 𝟙 (cells p) := by
  dsimp only [totalCoordinate]
  rw [K.ι_totalDesc]
  simp

private lemma total_signed_coordinate (p : ℕ) :
    (totalInput p 0 p (by omega) ≫ H.hom p (p + 1)) ≫ totalCoordinate p (p + 1) =
      (-1 : ℤˣ) ^ p • 𝟙 (cells p) := by
  dsimp only [totalInput, H]
  erw [ιTotal_verticalTotalHomotopy_hom, loop_cell, Linear.units_smul_comp,
    Category.id_comp, Linear.units_smul_comp, totalInput_coordinate]

private lemma signed_zero :
    (totalInput 0 0 0 rfl ≫ H.hom 0 1) ≫ totalCoordinate 0 1 = 𝟙 Q := by
  simpa only [pow_zero, one_smul] using total_signed_coordinate 0

private lemma signed_one :
    (totalInput 1 0 1 rfl ≫ H.hom 1 2) ≫ totalCoordinate 1 2 = -(𝟙 Q) := by
  simpa only [pow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] using
    total_signed_coordinate 1

example : (totalCoordinate 0 1).hom
    ((H.hom 0 1).hom ((totalInput 0 0 0 rfl).hom (1 : ℚ))) = 1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) signed_zero
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : (totalCoordinate 1 2).hom
    ((H.hom 1 2).hom ((totalInput 1 0 1 rfl).hom (1 : ℚ))) = -1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) signed_one
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

example : (totalCoordinate 1 2).hom
    ((H.hom 1 2).hom ((totalInput 1 0 1 rfl).hom (2 : ℚ))) = -2 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (2 : ℚ)) signed_one
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

example : H.hom 1 2 ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) signed_one
  simp only [hzero, comp_zero, zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  norm_num at h

private def finiteInput (k : ℕ) (p : Fin (k + 1)) (q n : ℕ) (hn : p.1 + q = n) :
    cells p.1 ⟶ (K.partialTotal k).X n :=
  K.partialTotalComponent k p q n hn

private def finiteCoordinate (k p n : ℕ) : (K.partialTotal k).X n ⟶ cells p :=
  (K.partialTotalι k).f n ≫ totalCoordinate p n

private lemma finite_signed_coordinate (k : ℕ) (p : Fin (k + 1)) :
    (finiteInput k p 0 p.1 (by omega) ≫
      (horizontalFilteredTotalHomotopy loop k).hom p.1 (p.1 + 1)) ≫
        finiteCoordinate k p.1 (p.1 + 1) = (-1 : ℤˣ) ^ p.1 • 𝟙 (cells p.1) := by
  calc
    _ = (finiteInput k p 0 p.1 (by omega) ≫
        ((horizontalFilteredTotalHomotopy loop k).hom p.1 (p.1 + 1) ≫
          (K.partialTotalι k).f (p.1 + 1))) ≫ totalCoordinate p.1 (p.1 + 1) := by
      dsimp only [finiteCoordinate]
      simp only [Category.assoc]
    _ = (finiteInput k p 0 p.1 (by omega) ≫
        ((K.partialTotalι k).f p.1 ≫ H.hom p.1 (p.1 + 1))) ≫
          totalCoordinate p.1 (p.1 + 1) := by
      rw [horizontalFilteredTotalHomotopy_toTotal]
    _ = (totalInput p.1 0 p.1 (by omega) ≫ H.hom p.1 (p.1 + 1)) ≫
        totalCoordinate p.1 (p.1 + 1) := by
      dsimp only [finiteInput, totalInput]
      rw [← Category.assoc _ ((K.partialTotalι k).f p.1) (H.hom p.1 (p.1 + 1)),
        K.partialTotalComponent_comp_partialTotalι]
    _ = _ := total_signed_coordinate p.1

example : (finiteCoordinate 1 1 2).hom
    (((horizontalFilteredTotalHomotopy loop 1).hom 1 2).hom
      ((finiteInput 1 (1 : Fin 2) 0 1 rfl).hom (1 : ℚ))) = -1 := by
  have hmap : (finiteInput 1 (1 : Fin 2) 0 1 rfl ≫
      (horizontalFilteredTotalHomotopy loop 1).hom 1 2) ≫ finiteCoordinate 1 1 2 = -(𝟙 Q) := by
    simpa only [Fin.val_one, cells, pow_one, Units.smul_def, Units.val_neg,
      Units.val_one, neg_one_smul] using
      finite_signed_coordinate 1 (1 : Fin 2)
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

example : (finiteCoordinate 0 0 1).hom
    (((horizontalFilteredTotalHomotopy loop 0).hom 0 1).hom
      ((finiteInput 0 (0 : Fin 1) 0 0 rfl).hom (1 : ℚ))) = 1 := by
  have hmap : (finiteInput 0 (0 : Fin 1) 0 0 rfl ≫
      (horizontalFilteredTotalHomotopy loop 0).hom 0 1) ≫ finiteCoordinate 0 0 1 = 𝟙 Q := by
    simpa only [Fin.val_zero, cells, pow_zero, one_smul] using
      finite_signed_coordinate 0 (0 : Fin 1)
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : (horizontalFilteredTotalHomotopy loop 1).hom 1 1 = 0 := by
  exact (horizontalFilteredTotalHomotopy loop 1).zero 1 1 (by decide)

example : (horizontalCompleteFilteredTotalHomotopy loop (⊥ : EInt)).hom 1 2 = 0 :=
  horizontalCompleteFilteredTotalHomotopy_hom_bot loop 1 2

example : (horizontalCompleteFilteredTotalHomotopy loop ((-1 : ℤ) : EInt)).hom 1 2 = 0 :=
  horizontalCompleteFilteredTotalHomotopy_hom_coe_of_neg loop (-1) (by decide) 1 2

example : (horizontalCompleteFilteredTotalHomotopy loop (⊤ : EInt)).hom 1 2 = H.hom 1 2 :=
  horizontalCompleteFilteredTotalHomotopy_hom_top loop 1 2


private abbrev h12 : (1 : ℕ) ≤ 2 := by decide
private abbrev transition := K.partialTotalMap h12

private lemma transition_input :
    finiteInput 1 (1 : Fin 2) 0 1 rfl ≫ transition.f 1 =
      finiteInput 2 (1 : Fin 3) 0 1 rfl := by
  simpa [finiteInput, transition] using
    K.partialTotalComponent_partialTotalMap h12 (1 : Fin 2) 0 1 rfl

private lemma transition_then_homotopy :
    (finiteInput 1 (1 : Fin 2) 0 1 rfl ≫
      (transition.f 1 ≫ (horizontalFilteredTotalHomotopy loop 2).hom 1 2)) ≫
        finiteCoordinate 2 1 2 = -(𝟙 Q) := by
  rw [← Category.assoc (finiteInput 1 (1 : Fin 2) 0 1 rfl) (transition.f 1)
    ((horizontalFilteredTotalHomotopy loop 2).hom 1 2), transition_input]
  simpa only [Fin.val_one, cells, pow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_smul] using
    finite_signed_coordinate 2 (1 : Fin 3)

private lemma homotopy_then_transition :
    ((finiteInput 1 (1 : Fin 2) 0 1 rfl ≫
      (horizontalFilteredTotalHomotopy loop 1).hom 1 2) ≫ transition.f 2) ≫
        finiteCoordinate 2 1 2 = -(𝟙 Q) := by
  have hnat := horizontalFilteredTotalHomotopy_naturality loop h12 1 2
  calc
    _ = (finiteInput 1 (1 : Fin 2) 0 1 rfl ≫
        ((horizontalFilteredTotalHomotopy loop 1).hom 1 2 ≫ transition.f 2)) ≫
          finiteCoordinate 2 1 2 := by
      rw [Category.assoc (finiteInput 1 (1 : Fin 2) 0 1 rfl)
        ((horizontalFilteredTotalHomotopy loop 1).hom 1 2) (transition.f 2)]
    _ = (finiteInput 1 (1 : Fin 2) 0 1 rfl ≫
        (transition.f 1 ≫ (horizontalFilteredTotalHomotopy loop 2).hom 1 2)) ≫
          finiteCoordinate 2 1 2 := by rw [← hnat]
    _ = _ := transition_then_homotopy

example : (finiteCoordinate 2 1 2).hom
    (((horizontalFilteredTotalHomotopy loop 2).hom 1 2).hom
      ((transition.f 1).hom ((finiteInput 1 (1 : Fin 2) 0 1 rfl).hom (1 : ℚ)))) = -1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) transition_then_homotopy
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

example : (finiteCoordinate 2 1 2).hom
    ((transition.f 2).hom (((horizontalFilteredTotalHomotopy loop 1).hom 1 2).hom
      ((finiteInput 1 (1 : Fin 2) 0 1 rfl).hom (1 : ℚ)))) = -1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) homotopy_then_transition
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

private def completeInput (k : ℕ) (p : Fin (k + 1)) (n : ℕ) (hn : p.1 = n) :
    cells p.1 ⟶ (K.partialTotalEIntFiltration.obj ((k : ℤ) : EInt)).X n :=
  finiteInput k p 0 n (by omega) ≫ (K.partialTotalEIntFiltrationObjIso k).inv.f n

private def completeCoordinate (k p n : ℕ) :
    (K.partialTotalEIntFiltration.obj ((k : ℤ) : EInt)).X n ⟶ cells p :=
  (partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f n ≫ totalCoordinate p n

private lemma completeInput_toTotal (k : ℕ) (p : Fin (k + 1)) (n : ℕ) (hn : p.1 = n) :
    completeInput k p n hn ≫ (partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f n =
      totalInput p.1 0 n (by omega) := by
  have htop : (eqToIso K.partialTotalEIntFiltration_obj_top).hom = 𝟙 T := rfl
  have hι : (K.partialTotalEIntFiltrationObjIso k).inv ≫
      partialTotalEIntFiltrationι K ((k : ℤ) : EInt) = K.partialTotalι k := by
    dsimp only [partialTotalEIntFiltrationι]
    erw [htop, Category.comp_id]
    exact K.partialTotalEIntFiltrationObjIso_inv_comp_toTop k
  have hιn : (K.partialTotalEIntFiltrationObjIso k).inv.f n ≫
      (partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f n = (K.partialTotalι k).f n := by
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom hι n
  change (finiteInput k p 0 n (by omega) ≫
    (K.partialTotalEIntFiltrationObjIso k).inv.f n) ≫ _ = _
  rw [Category.assoc, hιn]
  exact K.partialTotalComponent_comp_partialTotalι k p 0 n (by omega)

private lemma complete_signed_coordinate (k : ℕ) (p : Fin (k + 1)) :
    (completeInput k p p.1 rfl ≫
      (horizontalCompleteFilteredTotalHomotopy loop ((k : ℤ) : EInt)).hom
        p.1 (p.1 + 1)) ≫ completeCoordinate k p.1 (p.1 + 1) =
        (-1 : ℤˣ) ^ p.1 • 𝟙 (cells p.1) := by
  calc
    _ = (completeInput k p p.1 rfl ≫
        ((horizontalCompleteFilteredTotalHomotopy loop ((k : ℤ) : EInt)).hom
          p.1 (p.1 + 1) ≫ (partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f (p.1 + 1))) ≫
          totalCoordinate p.1 (p.1 + 1) := by
      dsimp only [completeCoordinate]
      simp only [Category.assoc]
    _ = (completeInput k p p.1 rfl ≫
        ((partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f p.1 ≫ H.hom p.1 (p.1 + 1))) ≫
          totalCoordinate p.1 (p.1 + 1) := by
      rw [horizontalCompleteFilteredTotalHomotopy_toTotal]
    _ = (totalInput p.1 0 p.1 (by omega) ≫ H.hom p.1 (p.1 + 1)) ≫
        totalCoordinate p.1 (p.1 + 1) := by
      rw [← Category.assoc _ ((partialTotalEIntFiltrationι K ((k : ℤ) : EInt)).f p.1)
        (H.hom p.1 (p.1 + 1)), completeInput_toTotal]
    _ = _ := total_signed_coordinate p.1

example : (completeCoordinate 1 1 2).hom
    (((horizontalCompleteFilteredTotalHomotopy loop ((1 : ℤ) : EInt)).hom 1 2).hom
      ((completeInput 1 (1 : Fin 2) 1 rfl).hom (1 : ℚ))) = -1 := by
  have hmap : (completeInput 1 (1 : Fin 2) 1 rfl ≫
      (horizontalCompleteFilteredTotalHomotopy loop ((1 : ℤ) : EInt)).hom 1 2) ≫
        completeCoordinate 1 1 2 = -(𝟙 Q) := by
    simpa only [Fin.val_one, cells, pow_one, Units.smul_def, Units.val_neg,
      Units.val_one, neg_one_smul] using
      complete_signed_coordinate 1 (1 : Fin 2)
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

example : (completeCoordinate 0 0 1).hom
    (((horizontalCompleteFilteredTotalHomotopy loop ((0 : ℤ) : EInt)).hom 0 1).hom
      ((completeInput 0 (0 : Fin 1) 0 rfl).hom (1 : ℚ))) = 1 := by
  have hmap : (completeInput 0 (0 : Fin 1) 0 rfl ≫
      (horizontalCompleteFilteredTotalHomotopy loop ((0 : ℤ) : EInt)).hom 0 1) ≫
        completeCoordinate 0 0 1 = 𝟙 Q := by
    simpa only [Fin.val_zero, cells, pow_zero, one_smul] using
      complete_signed_coordinate 0 (0 : Fin 1)
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

private abbrev FT := K.partialTotalEIntFiltration.obj (⊤ : EInt)
private abbrev F := (horizontalCompleteFiltrationCochainDiagram K).obj (⊤ : EInt)
private abbrev coH := horizontalCompleteFiltrationCochainHomotopy loop (⊤ : EInt)
private abbrev degree (p : ℕ) : ℤ := -(p : ℤ)

private def topInput (p : ℕ) : cells p ⟶ FT.X p :=
  totalInput p 0 p (by omega) ≫ (eqToIso K.partialTotalEIntFiltration_obj_top).inv.f p

private def topCoordinate (p : ℕ) : FT.X (p + 1) ⟶ cells p :=
  (eqToIso K.partialTotalEIntFiltration_obj_top).hom.f (p + 1) ≫
    totalCoordinate p (p + 1)

private lemma top_signed_coordinate (p : ℕ) :
    (topInput p ≫ (horizontalCompleteFilteredTotalHomotopy loop ⊤).hom p (p + 1)) ≫
      topCoordinate p = (-1 : ℤˣ) ^ p • 𝟙 (cells p) := by
  have hhom : (eqToIso K.partialTotalEIntFiltration_obj_top).hom = 𝟙 T := rfl
  have hinv : (eqToIso K.partialTotalEIntFiltration_obj_top).inv = 𝟙 T := rfl
  dsimp only [topInput, topCoordinate]
  rw [horizontalCompleteFilteredTotalHomotopy_hom_top]
  erw [hhom, hinv, HomologicalComplex.id_f, Category.comp_id, Category.id_comp]
  exact total_signed_coordinate p

private def cochainInput (p : ℕ) : cells p ⟶ F.X (degree p) :=
  topInput p ≫ (FT.extendXIso ComplexShape.embeddingDownNat
    (i := p) (i' := degree p) (by simp [degree])).inv

private def cochainCoordinate (p : ℕ) : F.X (degree (p + 1)) ⟶ cells p :=
  (FT.extendXIso ComplexShape.embeddingDownNat
    (i := p + 1) (i' := degree (p + 1)) (by simp [degree])).hom ≫ topCoordinate p

private lemma cochain_signed_coordinate (p : ℕ) :
    (cochainInput p ≫ coH.hom (degree p) (degree (p + 1))) ≫ cochainCoordinate p =
      (-1 : ℤˣ) ^ p • 𝟙 (cells p) := by
  dsimp only [cochainInput, cochainCoordinate, coH,
    horizontalCompleteFiltrationCochainHomotopy]
  rw [_root_.Homotopy.extend_hom_eq _ ComplexShape.embeddingDownNat
    (i := p) (j := p + 1) (by simp [degree]) (by simp [degree])]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using top_signed_coordinate p

private abbrev interval : ComposableArrows EInt 1 := ComposableArrows.mk₁ (𝟙 (⊤ : EInt))
private abbrev u : F ⟶ F := (horizontalCompleteFiltrationCochainDiagram K).map
  (interval.map' 0 1)
private abbrev cone := CochainComplex.mappingCone u
private abbrev coneH := horizontalCompleteFiltrationMappingConeHomotopy loop interval

private def upperInput (p : ℕ) : cells p ⟶ cone.X (degree p) :=
  cochainInput p ≫ (CochainComplex.mappingCone.inr u).f (degree p)

private def upperCoordinate (p : ℕ) : cone.X (degree (p + 1)) ⟶ cells p :=
  (CochainComplex.mappingCone.snd u).v (degree (p + 1)) (degree (p + 1)) (by simp) ≫
    cochainCoordinate p

private def lowerInput (p : ℕ) : cells p ⟶ cone.X (degree p - 1) :=
  cochainInput p ≫ (CochainComplex.mappingCone.inl u).v (degree p) (degree p - 1) (by omega)

private def lowerCoordinate (p : ℕ) : cone.X (degree (p + 1) - 1) ⟶ cells p :=
  (CochainComplex.mappingCone.fst u).1.v
    (degree (p + 1) - 1) (degree (p + 1)) (by omega) ≫ cochainCoordinate p

private lemma upper_signed_coordinate (p : ℕ) :
    (upperInput p ≫ coneH.hom (degree p) (degree (p + 1))) ≫ upperCoordinate p =
      (-1 : ℤˣ) ^ p • 𝟙 (cells p) := by
  have h := horizontalCompleteFiltrationMappingConeHomotopy_inr loop interval
    (degree p) (degree (p + 1))
  change (CochainComplex.mappingCone.inr u).f (degree p) ≫
      coneH.hom (degree p) (degree (p + 1)) =
    coH.hom (degree p) (degree (p + 1)) ≫
      (CochainComplex.mappingCone.inr u).f (degree (p + 1)) at h
  dsimp only [upperInput, upperCoordinate]
  calc
    _ = (cochainInput p ≫ ((CochainComplex.mappingCone.inr u).f (degree p) ≫
          coneH.hom (degree p) (degree (p + 1)))) ≫
        ((CochainComplex.mappingCone.snd u).v
          (degree (p + 1)) (degree (p + 1)) (by simp) ≫ cochainCoordinate p) := by
      erw [Category.assoc (cochainInput p)
        ((CochainComplex.mappingCone.inr u).f (degree p))
        (coneH.hom (degree p) (degree (p + 1)))]
    _ = _ := by
      erw [h, Category.assoc, Category.assoc,
        CochainComplex.mappingCone.inr_f_snd_v_assoc]
      simpa only [Category.assoc] using cochain_signed_coordinate p

private lemma lower_signed_coordinate (p : ℕ) :
    (lowerInput p ≫ coneH.hom (degree p - 1) (degree (p + 1) - 1)) ≫ lowerCoordinate p =
      -((-1 : ℤˣ) ^ p • 𝟙 (cells p)) := by
  have h := horizontalCompleteFiltrationMappingConeHomotopy_inl loop interval
    (degree p - 1) (degree (p + 1) - 1)
  have hp : degree p - 1 + 1 = degree p := sub_add_cancel _ _
  have hp' : degree (p + 1) - 1 + 1 = degree (p + 1) := sub_add_cancel _ _
  erw [hp, hp'] at h
  change (CochainComplex.mappingCone.inl u).v (degree p) (degree p - 1) (by omega) ≫
      coneH.hom (degree p - 1) (degree (p + 1) - 1) =
    -(coH.hom (degree p) (degree (p + 1))) ≫
      (CochainComplex.mappingCone.inl u).v
        (degree (p + 1)) (degree (p + 1) - 1) (by omega) at h
  dsimp only [lowerInput, lowerCoordinate]
  calc
    _ = (cochainInput p ≫ ((CochainComplex.mappingCone.inl u).v
          (degree p) (degree p - 1) (by omega) ≫
          coneH.hom (degree p - 1) (degree (p + 1) - 1))) ≫
        ((CochainComplex.mappingCone.fst u).1.v
          (degree (p + 1) - 1) (degree (p + 1)) (by omega) ≫ cochainCoordinate p) := by
      erw [Category.assoc (cochainInput p)
        ((CochainComplex.mappingCone.inl u).v (degree p) (degree p - 1) (by omega))
        (coneH.hom (degree p - 1) (degree (p + 1) - 1))]
    _ = _ := by
      erw [h, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.neg_comp,
        Category.assoc, Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc]
      simpa only [Category.assoc] using congrArg Neg.neg (cochain_signed_coordinate p)

example : (upperCoordinate 0).hom
    ((coneH.hom (degree 0) (degree 1)).hom ((upperInput 0).hom (1 : ℚ))) = 1 := by
  have hmap : (upperInput 0 ≫ coneH.hom (degree 0) (degree 1)) ≫
      upperCoordinate 0 = 𝟙 Q := by
    simpa only [pow_zero, one_smul] using upper_signed_coordinate 0
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  change (upperCoordinate 0).hom
    ((coneH.hom (degree 0) (degree 1)).hom ((upperInput 0).hom (1 : ℚ))) = 1 at h
  exact h

example : (lowerCoordinate 0).hom
    ((coneH.hom (degree 0 - 1) (degree 1 - 1)).hom ((lowerInput 0).hom (1 : ℚ))) = -1 := by
  have hmap : (lowerInput 0 ≫ coneH.hom (degree 0 - 1) (degree 1 - 1)) ≫
      lowerCoordinate 0 = -(𝟙 Q) := by
    simpa only [pow_zero, one_smul] using lower_signed_coordinate 0
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  change (lowerCoordinate 0).hom
    ((coneH.hom (degree 0 - 1) (degree 1 - 1)).hom ((lowerInput 0).hom (1 : ℚ))) = -1 at h
  exact h

example : (lowerCoordinate 1).hom
    ((coneH.hom (degree 1 - 1) (degree 2 - 1)).hom ((lowerInput 1).hom (1 : ℚ))) = 1 := by
  have hmap : (lowerInput 1 ≫ coneH.hom (degree 1 - 1) (degree 2 - 1)) ≫
      lowerCoordinate 1 = 𝟙 Q := by
    simpa only [pow_one, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_smul, neg_neg] using lower_signed_coordinate 1
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  change (lowerCoordinate 1).hom
    ((coneH.hom (degree 1 - 1) (degree 2 - 1)).hom ((lowerInput 1).hom (1 : ℚ))) = 1 at h
  exact h

example : (upperCoordinate 1).hom
    ((coneH.hom (degree 1) (degree 2)).hom ((upperInput 1).hom (1 : ℚ))) = -1 := by
  have hmap : (upperInput 1 ≫ coneH.hom (degree 1) (degree 2)) ≫
      upperCoordinate 1 = -(𝟙 Q) := by
    simpa only [pow_one, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_smul] using upper_signed_coordinate 1
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hmap
  change (upperCoordinate 1).hom
    ((coneH.hom (degree 1) (degree 2)).hom ((upperInput 1).hom (1 : ℚ))) = -1 at h
  exact h

end FirstQuadrantCompleteFiltrationHomotopySigns
