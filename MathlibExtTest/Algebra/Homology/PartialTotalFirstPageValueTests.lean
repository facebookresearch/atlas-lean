/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.PartialTotalFirstPageDifferential
import MathlibExt.Algebra.Homology.SpectralObjectMapNaturality
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero coefficient classes in a partial-total filtration

The integer bicomplex has its sole nonzero cell at `(0,0)`. The class of one is formed from
its retained-cell coprojection, a native cycle lift and the homology projection. An independent
cokernel-desc coordinate recovers the original integer. Coefficient tripling is constructed on
the bicomplex before its induced partial-total or spectral maps are used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Limits HomologicalComplex₂
open scoped ZeroObject

namespace PartialTotalFirstPageValueTests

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

private abbrev T := K.total (ComplexShape.down ℕ)
private abbrev P := K.partialTotal 0
private def triple : K ⟶ K := (3 : ℕ) • 𝟙 K
private abbrev tripleZ : Z ⟶ Z := (3 : ℕ) • 𝟙 Z
private abbrev tripleP := K.partialTotalHom triple 0

private lemma triple_cell : (triple.f 0).f 0 = tripleZ := by
  simp only [triple, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]

private lemma tripleZ_one : tripleZ.hom (1 : ℤ) = 3 := by
  change (3 : ℕ) • (1 : ℤ) = 3
  rfl

private lemma cell_isZero (p q : ℕ) (h : p + q ≠ 0) : IsZero ((K.X p).X q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact False.elim (h rfl)
    | succ q =>
      change IsZero (0 : C)
      exact isZero_zero C
  | succ p =>
    change IsZero (((0 : ChainComplex C ℕ)).X q)
    exact (HomologicalComplex.eval C (ComplexShape.down ℕ) q).map_isZero (isZero_zero _)

private lemma total_d10 : T.d 1 0 = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have h : p + q = 1 := hpq
  exact (cell_isZero p q (by omega)).eq_of_src _ _

private lemma partial_d10 : P.d 1 0 = 0 := by
  apply (cancel_mono ((K.partialTotalι 0).f 0)).1
  rw [zero_comp, ← (K.partialTotalι 0).comm 1 0, total_d10, comp_zero]

private abbrev totalInput : Z ⟶ T.X 0 := K.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
private abbrev partialInput : Z ⟶ P.X 0 := K.partialTotalComponent 0 (0 : Fin 1) 0 0 rfl

private def totalRecover : T.X 0 ⟶ Z :=
  K.totalDesc (fun p q h => by
    change p + q = 0 at h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact 𝟙 Z)

private abbrev partialRecover : P.X 0 ⟶ Z := (K.partialTotalι 0).f 0 ≫ totalRecover

private lemma totalInput_recover : totalInput ≫ totalRecover = 𝟙 Z :=
  K.ι_totalDesc _ 0 0 rfl

private lemma partialInput_recover : partialInput ≫ partialRecover = 𝟙 Z := by
  rw [← Category.assoc, K.partialTotalComponent_comp_partialTotalι]
  exact totalInput_recover

private lemma partialInput_triple : partialInput ≫ tripleP.f 0 = tripleZ ≫ partialInput := by
  exact (K.partialTotalComponent_naturality triple 0 (0 : Fin 1) 0 0 rfl).trans
    (congrArg (fun f => f ≫ partialInput) triple_cell)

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

private lemma rawClass_map {S S' : ShortComplex C} (f : S ⟶ S')
    (j : Z ⟶ S.X₂) (hj : j ≫ S.g = 0) (j' : Z ⟶ S'.X₂) (hj' : j' ≫ S'.g = 0)
    (h : j ≫ f.τ₂ = j') :
    rawClass S j hj ≫ ShortComplex.homologyMap f = rawClass S' j' hj' := by
  dsimp only [rawClass]
  rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc,
    ShortComplex.liftCycles_comp_cyclesMap]
  simpa only [h]

private lemma rawClass_precomp (S : ShortComplex C) (j : Z ⟶ S.X₂)
    (hj : j ≫ S.g = 0) (a : Z ⟶ Z) :
    rawClass S (a ≫ j) (by rw [Category.assoc, hj, comp_zero]) = a ≫ rawClass S j hj := by
  exact (congrArg (fun f => f ≫ S.homologyπ) (S.comp_liftCycles j hj a).symm).trans
    (Category.assoc a (S.liftCycles j hj) S.homologyπ)

private lemma partial_sc_f_zero : (P.sc 0).f = 0 := by
  change P.d ((ComplexShape.down ℕ).prev 0) 0 = 0
  by_cases h : (ComplexShape.down ℕ).prev 0 = 1
  · rw [h]
    exact partial_d10
  · exact P.shape _ 0 (by simpa [ComplexShape.down_Rel, eq_comm] using h)

private lemma partial_cycle : partialInput ≫ (P.sc 0).g = 0 := by
  change partialInput ≫ P.d 0 ((ComplexShape.down ℕ).next 0) = 0
  rw [P.shape 0 _ (by simp [ComplexShape.down_Rel]), comp_zero]

private abbrev partialClass : Z ⟶ P.homology 0 := rawClass (P.sc 0) partialInput partial_cycle
private abbrev partialCoordinate : P.homology 0 ⟶ Z :=
  coordinate (P.sc 0) partialRecover partial_sc_f_zero

private lemma partialClass_coordinate : partialClass ≫ partialCoordinate = 𝟙 Z := by
  rw [rawClass_coordinate, partialInput_recover]

private lemma partialClass_triple :
    partialClass ≫ HomologicalComplex.homologyMap tripleP 0 = tripleZ ≫ partialClass := by
  exact (rawClass_map
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) 0).map tripleP)
    partialInput partial_cycle (tripleZ ≫ partialInput)
    (by rw [Category.assoc, partial_cycle, comp_zero]) partialInput_triple).trans
      (rawClass_precomp _ _ _ _)

example : partialCoordinate.hom (partialClass.hom (1 : ℤ)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) partialClass_coordinate
  change partialCoordinate.hom (partialClass.hom (1 : ℤ)) = 1 at h
  exact h

example : partialClass.hom (1 : ℤ) ≠ 0 := by
  intro hz
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) partialClass_coordinate
  change partialCoordinate.hom (partialClass.hom (1 : ℤ)) = 1 at h
  rw [hz, map_zero] at h
  exact zero_ne_one h

example : (HomologicalComplex.homologyMap tripleP 0).hom (partialClass.hom (1 : ℤ)) =
    partialClass.hom (3 : ℤ) := by
  have h := congrArg (fun f : Z ⟶ P.homology 0 => f.hom (1 : ℤ)) partialClass_triple
  change (HomologicalComplex.homologyMap tripleP 0).hom (partialClass.hom (1 : ℤ)) =
    partialClass.hom (tripleZ.hom (1 : ℤ)) at h
  exact h.trans (congrArg partialClass.hom tripleZ_one)

private abbrev U := K.partialTotalEIntFiltration.obj ((0 : ℤ) : EInt)
private abbrev D := K.partialTotalCochainFiltration
private abbrev upper := D.obj ((0 : ℤ) : EInt)
private abbrev lower := D.obj ((-1 : ℤ) : EInt)
private abbrev u : ((-1 : ℤ) : EInt) ⟶ ((0 : ℤ) : EInt) := homOfLE (by decide)
private abbrev interval := ComposableArrows.mk₁ u
private abbrev a : lower ⟶ upper := D.map u
private abbrev cone := CochainComplex.mappingCone a
private abbrev S := K.partialTotalSpectralObject

private abbrev upperChainIso : U ≅ P := K.partialTotalEIntFiltrationObjIso 0
private abbrev upperZeroIso : upper.X 0 ≅ P.X 0 :=
  U.extendXIso ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl ≪≫
    (HomologicalComplex.eval C (ComplexShape.down ℕ) 0).mapIso upperChainIso

private abbrev upperInput : Z ⟶ upper.X 0 := partialInput ≫ upperZeroIso.inv
private abbrev upperRecover : upper.X 0 ⟶ Z := upperZeroIso.hom ≫ partialRecover

private lemma upperInput_recover : upperInput ≫ upperRecover = 𝟙 Z := by
  exact (Category.assoc partialInput upperZeroIso.inv
    (upperZeroIso.hom ≫ partialRecover)).trans
      ((congrArg (fun f => partialInput ≫ f)
        (Iso.inv_hom_id_assoc upperZeroIso partialRecover)).trans partialInput_recover)

private lemma U_d10 : U.d 1 0 = 0 := by
  let _ : IsIso (upperChainIso.hom.f 0) := by
    change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) 0).map upperChainIso.hom)
    infer_instance
  apply (cancel_mono (upperChainIso.hom.f 0)).1
  rw [zero_comp, ← upperChainIso.hom.comm 1 0, partial_d10, comp_zero]

private lemma upper_d01 : upper.d 0 1 = 0 :=
  U.extend_d_from_eq_zero ComplexShape.embeddingDownNat 0 1 0 rfl (by decide)

private lemma upper_dneg : upper.d (-1) 0 = 0 := by
  change (U.extend ComplexShape.embeddingDownNat).d (-1) 0 = 0
  rw [U.extend_d_eq ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl), U_d10, zero_comp, comp_zero]

private lemma lower_isZero : IsZero lower := by
  change IsZero ((ComplexShape.embeddingDownNat.extendFunctor C).obj
    (K.partialTotalEIntFiltration.obj ((-1 : ℤ) : EInt)))
  apply Functor.map_isZero
  change IsZero (Functor.nonnegativeIntObj K.partialTotalFunctor (-1))
  exact Functor.isZero_nonnegativeIntObj_of_neg K.partialTotalFunctor (-1) (by decide)

private abbrev coneInput : Z ⟶ cone.X 0 := upperInput ≫ (CochainComplex.mappingCone.inr a).f 0
private abbrev coneRecover : cone.X 0 ⟶ Z :=
  (CochainComplex.mappingCone.snd a).v 0 0 rfl ≫ upperRecover

private lemma coneInput_recover : coneInput ≫ coneRecover = 𝟙 Z := by
  rw [coneInput, coneRecover, Category.assoc,
    CochainComplex.mappingCone.inr_f_snd_v_assoc, upperInput_recover]

private lemma cone_dneg : cone.d (-1) 0 = 0 := by
  apply CochainComplex.mappingCone.ext_from a 0 (-1) (by decide)
  · exact ((HomologicalComplex.eval C (ComplexShape.up ℤ) 0).map_isZero lower_isZero).eq_of_src _ _
  · rw [CochainComplex.mappingCone.inr_f_d, upper_dneg, zero_comp, comp_zero]

private lemma cone_sc_f : (cone.sc 0).f = 0 := by
  change cone.d ((ComplexShape.up ℤ).prev 0) 0 = 0
  by_cases h : (ComplexShape.up ℤ).prev 0 = -1
  · rw [h]
    exact cone_dneg
  · exact cone.shape _ 0 (by simpa [ComplexShape.up_Rel] using h)

private lemma cone_cycle : coneInput ≫ (cone.sc 0).g = 0 := by
  change coneInput ≫ cone.d 0 ((ComplexShape.up ℤ).next 0) = 0
  by_cases h : (ComplexShape.up ℤ).next 0 = 1
  · rw [h]
    change (upperInput ≫ (CochainComplex.mappingCone.inr a).f 0) ≫ cone.d 0 1 = 0
    rw [Category.assoc, CochainComplex.mappingCone.inr_f_d, upper_d01, zero_comp, comp_zero]
  · rw [cone.shape 0 _ (by simpa [ComplexShape.up_Rel] using h), comp_zero]

private abbrev coneClass := rawClass (cone.sc 0) coneInput cone_cycle
private abbrev coneCoordinate := coordinate (cone.sc 0) coneRecover cone_sc_f

private lemma coneClass_coordinate : coneClass ≫ coneCoordinate = 𝟙 Z := by
  rw [rawClass_coordinate, coneInput_recover]

private abbrev Hiso := K.partialTotalSpectralObjectHObjIso 0 (show ((-1 : ℤ) : EInt) ≤ 0 by decide)
private abbrev Hclass : Z ⟶ (S.H 0).obj interval := coneClass ≫ Hiso.inv
private abbrev Hcoordinate : (S.H 0).obj interval ⟶ Z := Hiso.hom ≫ coneCoordinate

private lemma Hclass_coordinate : Hclass ≫ Hcoordinate = 𝟙 Z := by
  exact (Category.assoc coneClass Hiso.inv (Hiso.hom ≫ coneCoordinate)).trans
    ((congrArg (fun f => coneClass ≫ f) (Iso.inv_hom_id_assoc Hiso coneCoordinate)).trans
      coneClass_coordinate)

private abbrev f₁ : ((-1 : ℤ) : EInt) ⟶ ((-1 : ℤ) : EInt) := 𝟙 _
private abbrev f₃ : ((0 : ℤ) : EInt) ⟶ ((0 : ℤ) : EInt) := 𝟙 _
private abbrev eShort := S.shortComplex f₁ u f₃ (-1) 0 1 rfl rfl
private abbrev E := S.E f₁ u f₃ (-1) 0 1 rfl rfl

private lemma eShort_f : eShort.f = 0 :=
  S.δ_eq_zero_of_isIso₂ u f₃ (by infer_instance) (-1) 0 rfl

private lemma eShort_g : eShort.g = 0 :=
  S.δ_eq_zero_of_isIso₁ f₁ u (by infer_instance) 0 1 rfl

private lemma Hclass_cycle : Hclass ≫ eShort.g = 0 :=
  (congrArg (fun f : eShort.X₂ ⟶ eShort.X₃ => Hclass ≫ f) eShort_g).trans comp_zero

private abbrev Eclass : Z ⟶ E := rawClass eShort Hclass Hclass_cycle

private abbrev Ecoordinate : E ⟶ Z := coordinate eShort Hcoordinate eShort_f

private lemma Eclass_coordinate : Eclass ≫ Ecoordinate = 𝟙 Z :=
  (rawClass_coordinate eShort Hclass Hclass_cycle Hcoordinate eShort_f).trans
    Hclass_coordinate

private def doubleS : S ⟶ S where
  hom n := (2 : ℕ) • 𝟙 (S.H n)
  comm n₀ n₁ h {i j k} f g := by
    change S.δ f g n₀ n₁ h ≫ ((2 : ℕ) • 𝟙 _) =
      ((2 : ℕ) • 𝟙 _) ≫ S.δ f g n₀ n₁ h
    simp only [comp_nsmul, nsmul_comp, Category.id_comp, Category.comp_id]

private abbrev doubleZ : Z ⟶ Z := (2 : ℕ) • 𝟙 Z
private abbrev doubleE := doubleS.EMap f₁ u f₃ (-1) 0 1 rfl rfl

private lemma Hclass_double : Hclass ≫ (doubleS.hom 0).app interval = doubleZ ≫ Hclass := by
  change Hclass ≫ ((2 : ℕ) • 𝟙 _) = ((2 : ℕ) • 𝟙 Z) ≫ Hclass
  simp only [comp_nsmul, nsmul_comp, Category.comp_id, Category.id_comp]

private lemma double_Hclass_cycle : (doubleZ ≫ Hclass) ≫ eShort.g = 0 :=
  (Category.assoc doubleZ Hclass eShort.g).trans
    ((congrArg (fun f : Z ⟶ eShort.X₃ => doubleZ ≫ f) Hclass_cycle).trans comp_zero)

private lemma Eclass_double : Eclass ≫ doubleE = doubleZ ≫ Eclass :=
  (rawClass_map (doubleS.shortComplexMap f₁ u f₃ (-1) 0 1 rfl rfl)
    Hclass Hclass_cycle (doubleZ ≫ Hclass) double_Hclass_cycle Hclass_double).trans
      (rawClass_precomp _ _ _ _)

example : Ecoordinate.hom (Eclass.hom (1 : ℤ)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) Eclass_coordinate
  change Ecoordinate.hom (Eclass.hom (1 : ℤ)) = 1 at h
  exact h

example : Eclass.hom (1 : ℤ) ≠ 0 := by
  intro hz
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) Eclass_coordinate
  change Ecoordinate.hom (Eclass.hom (1 : ℤ)) = 1 at h
  rw [hz, map_zero] at h
  exact zero_ne_one h

example : Ecoordinate.hom (doubleE.hom (Eclass.hom (1 : ℤ))) = 2 := by
  have h : (Eclass ≫ doubleE) ≫ Ecoordinate = doubleZ :=
    (congrArg (fun f => f ≫ Ecoordinate) Eclass_double).trans
      ((Category.assoc doubleZ Eclass Ecoordinate).trans
        ((congrArg (fun f => doubleZ ≫ f) Eclass_coordinate).trans (Category.comp_id doubleZ)))
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  change Ecoordinate.hom (doubleE.hom (Eclass.hom (1 : ℤ))) = (2 : ℕ) • (1 : ℤ) at hv
  exact hv.trans rfl

example : doubleE.hom (Eclass.hom (1 : ℤ)) ≠ 0 := by
  intro hz
  have h := Eclass_double
  have hc : (Eclass ≫ doubleE) ≫ Ecoordinate = doubleZ :=
    (congrArg (fun f => f ≫ Ecoordinate) h).trans
      ((Category.assoc doubleZ Eclass Ecoordinate).trans
        ((congrArg (fun f => doubleZ ≫ f) Eclass_coordinate).trans (Category.comp_id doubleZ)))
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hc
  change Ecoordinate.hom (doubleE.hom (Eclass.hom (1 : ℤ))) = (2 : ℤ) at hv
  rw [hz, map_zero] at hv
  exact (by decide : (0 : ℤ) ≠ 2) hv

private abbrev sameInterval : ComposableArrows.mk₃ f₁ u f₃ ⟶
    ComposableArrows.mk₃ f₁ u f₃ := 𝟙 _

private abbrev intervalEMap : E ⟶ E :=
  S.map f₁ u f₃ f₁ u f₃ sameInterval (-1) 0 1 rfl rfl

private lemma intervalEMap_id : intervalEMap = 𝟙 E :=
  S.map_id f₁ u f₃ (-1) 0 1 rfl rfl

private lemma doubled_class_coordinate : (Eclass ≫ doubleE) ≫ Ecoordinate = doubleZ :=
  (congrArg (fun f => f ≫ Ecoordinate) Eclass_double).trans
    ((Category.assoc doubleZ Eclass Ecoordinate).trans
      ((congrArg (fun f => doubleZ ≫ f) Eclass_coordinate).trans (Category.comp_id doubleZ)))

example : Ecoordinate.hom
    ((intervalEMap ≫ doubleE).hom (Eclass.hom (1 : ℤ))) = 2 := by
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ))
    (show Eclass ≫ (intervalEMap ≫ doubleE) ≫ Ecoordinate = doubleZ from by
      rw [intervalEMap_id, Category.id_comp]
      exact (Category.assoc Eclass doubleE Ecoordinate).symm.trans doubled_class_coordinate)
  change Ecoordinate.hom ((intervalEMap ≫ doubleE).hom (Eclass.hom (1 : ℤ))) =
    (2 : ℕ) • (1 : ℤ) at hv
  exact hv.trans rfl

example : Ecoordinate.hom
    ((doubleE ≫ intervalEMap).hom (Eclass.hom (1 : ℤ))) = 2 := by
  have h := CategoryTheory.Abelian.SpectralObject.Hom.map_EMap
    doubleS f₁ u f₃ f₁ u f₃ sameInterval (-1) 0 1 rfl rfl
  have hc : intervalEMap ≫ doubleE = doubleE ≫ intervalEMap := h
  have hv := congrArg (fun f : E ⟶ E => Ecoordinate.hom (f.hom (Eclass.hom (1 : ℤ)))) hc
  have hl : Ecoordinate.hom
      ((intervalEMap ≫ doubleE).hom (Eclass.hom (1 : ℤ))) = 2 := by
    rw [intervalEMap_id, Category.id_comp]
    have hm := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) doubled_class_coordinate
    change Ecoordinate.hom (doubleE.hom (Eclass.hom (1 : ℤ))) =
      (2 : ℕ) • (1 : ℤ) at hm
    exact hm.trans rfl
  exact hv.symm.trans hl

private abbrev core := CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local instance : S.HasSpectralSequence core := by infer_instance
private abbrev pages := S.spectralSequence core

private def firstPageCoordinate : (pages.page 1).X (0, 0) ≅ E :=
  S.spectralSequencePageXIso core 1 (by decide) (0, 0)
    ((-1 : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) ((0 : ℤ) : EInt)
    (by rfl) (by rfl) (by rfl) (by rfl) (-1) 0 1 rfl rfl rfl

private def firstPageClass : (pages.page 1).X (0, 0) :=
  firstPageCoordinate.inv.hom (Eclass.hom (1 : ℤ))

private lemma firstPageRecover : firstPageCoordinate.hom.hom firstPageClass =
    Eclass.hom (1 : ℤ) := by
  have h := congrArg (fun f : E ⟶ E => f.hom (Eclass.hom (1 : ℤ)))
    firstPageCoordinate.inv_hom_id
  change firstPageCoordinate.hom.hom firstPageClass = Eclass.hom (1 : ℤ) at h
  exact h

example : firstPageClass ≠ 0 := by
  intro hz
  have h := firstPageRecover
  rw [hz, map_zero] at h
  have hc := congrArg (fun x : E => Ecoordinate.hom x) h
  have hu := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) Eclass_coordinate
  change Ecoordinate.hom (Eclass.hom (1 : ℤ)) = 1 at hu
  have hc0 : (0 : ℤ) = Ecoordinate.hom (Eclass.hom (1 : ℤ)) := by
    simpa only [map_zero] using hc
  exact zero_ne_one (hc0.trans hu)

example : ((pages.page 1).d (0, 0) (0, 0)).hom firstPageClass = 0 := by
  rw [K.partialTotalSpectralSequenceFirstPage_d_zero]
  rfl

example :
    (K.partialTotalSpectralSequenceFirstPageRowIso 0 0).hom.hom firstPageClass ≠ 0 := by
  intro hz
  have h := congrArg
    (fun f : (pages.page 1).X (0, 0) ⟶ (pages.page 1).X (0, 0) => f.hom firstPageClass)
    (K.partialTotalSpectralSequenceFirstPageRowIso 0 0).hom_inv_id
  change (K.partialTotalSpectralSequenceFirstPageRowIso 0 0).inv.hom
    ((K.partialTotalSpectralSequenceFirstPageRowIso 0 0).hom.hom firstPageClass) =
      firstPageClass at h
  rw [hz, map_zero] at h
  have hp := congrArg (fun x : (pages.page 1).X (0, 0) => firstPageCoordinate.hom.hom x) h
  have hp0 : (0 : E) = firstPageCoordinate.hom.hom firstPageClass := by
    simpa only [map_zero] using hp
  have he : (0 : E) = Eclass.hom (1 : ℤ) := hp0.trans firstPageRecover
  have hu := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) Eclass_coordinate
  change Ecoordinate.hom (Eclass.hom (1 : ℤ)) = 1 at hu
  have hc : (0 : ℤ) = Ecoordinate.hom (Eclass.hom (1 : ℤ)) := by
    simpa only [map_zero] using congrArg (fun x : E => Ecoordinate.hom x) he
  exact zero_ne_one (hc.trans hu)

end PartialTotalFirstPageValueTests
