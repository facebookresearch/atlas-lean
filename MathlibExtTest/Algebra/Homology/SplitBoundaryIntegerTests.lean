/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeExtBoundary
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionRealization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# A nonzero integer boundary in a degreewise split sequence

Both endpoint cochain complexes have zero differential on the integers. The middle complex
has two integer coordinates at every degree and a single differential from its second
degree-zero coordinate to its first degree-one coordinate, multiplying by five. The sequence
is split in every degree. Its actual connecting map sends homology coordinate one to five;
the cone convention uses the negative of the same representative.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace MathlibExtTest.SplitBoundaryInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private def five : N ⟶ N := ModuleCat.ofHom ((5 : ℤ) • LinearMap.id)
private def bridge : N ⊞ N ⟶ N ⊞ N := biprod.snd ≫ five ≫ biprod.inl

private abbrev Z : CochainComplex C ℤ where
  X _ := N
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev M : CochainComplex C ℤ where
  X _ := N ⊞ N
  d i j := if i = 0 ∧ j = 1 then bridge else 0
  shape i j hn := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      exact False.elim (hn rfl)
    · exact ite_eq_right h
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]

private def inclusion : Z ⟶ M where
  f _ := biprod.inl
  comm' i j _ := by
    change (biprod.inl : N ⟶ N ⊞ N) ≫
      (if i = 0 ∧ j = 1 then bridge else 0) = (0 : N ⟶ N) ≫ biprod.inl
    by_cases h : i = 0 ∧ j = 1
    · rw [ite_eq_left h]
      change (biprod.inl : N ⟶ N ⊞ N) ≫
        (biprod.snd ≫ five ≫ biprod.inl) = (0 : N ⟶ N) ≫ biprod.inl
      have hzero : (biprod.inl : N ⟶ N ⊞ N) ≫ (biprod.snd : N ⊞ N ⟶ N) = 0 :=
        biprod.inl_snd
      simpa only [Category.assoc, zero_comp] using
        congrArg (fun f : N ⟶ N => f ≫ five ≫ (biprod.inl : N ⟶ N ⊞ N)) hzero
    · simp only [ite_eq_right h, comp_zero, zero_comp]

private def projection : M ⟶ Z where
  f _ := biprod.snd
  comm' i j _ := by
    change (biprod.snd : N ⊞ N ⟶ N) ≫ (0 : N ⟶ N) =
      (if i = 0 ∧ j = 1 then bridge else 0) ≫ biprod.snd
    by_cases h : i = 0 ∧ j = 1
    · simp only [ite_eq_left h, bridge, Category.assoc, biprod.inl_snd,
        comp_zero, zero_comp]
    · simp only [ite_eq_right h, comp_zero, zero_comp]

private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk inclusion projection (by
    apply HomologicalComplex.Hom.ext
    funext n
    change (biprod.inl : N ⟶ N ⊞ N) ≫ (biprod.snd : N ⊞ N ⟶ N) = (0 : N ⟶ N)
    exact biprod.inl_snd)

private def splitting (n : ℤ) : (S.map (eval C (.up ℤ) n)).Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct N N

private theorem short_exact : S.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  exact fun n => (splitting n).shortExact

private def representative : N ⟶ N :=
  HomologicalComplex.SplitBoundary.representative S splitting 0 1 (𝟙 N)

private theorem representative_eq : representative = five := by
  change ((𝟙 N) ≫ biprod.inr) ≫ bridge ≫ biprod.fst = five
  simp only [bridge, Category.id_comp, Category.assoc, biprod.inr_snd_assoc,
    biprod.inl_fst, Category.comp_id]

example : representative.hom 1 = (5 : ℤ) := by
  rw [representative_eq]
  rfl

private def zeroData (n : ℤ) : (Z.sc n).HomologyData :=
  ShortComplex.HomologyData.ofZeros (Z.sc n) rfl rfl
private def zeroIso (n : ℤ) : Z.homology n ≅ N := (zeroData n).left.homologyIso

private theorem zero_projection (n : ℤ) :
    Z.homologyπ n ≫ (zeroIso n).hom = Z.iCycles n := by
  have hp := (zeroData n).left.homologyπ_comp_homologyIso_hom
  have hi := (zeroData n).left.cyclesIso_hom_comp_i
  exact hp.trans hi

private def cycleUnit : N ⟶ Z.cycles 0 :=
  Z.liftCycles (i := 0) (𝟙 N) 1 (ComplexShape.next_eq' _ (by rfl)) (by simp)
private def classUnit : N ⟶ Z.homology 0 := cycleUnit ≫ Z.homologyπ 0

private theorem class_coordinate : classUnit ≫ (zeroIso 0).hom = 𝟙 N := by
  have h : classUnit ≫ (zeroIso 0).hom = cycleUnit ≫ Z.iCycles 0 :=
    (Category.assoc cycleUnit (Z.homologyπ 0) (zeroIso 0).hom).trans
      (congrArg (fun f : Z.cycles 0 ⟶ N => cycleUnit ≫ f) (zero_projection 0))
  exact h.trans (Z.liftCycles_i _ _ _ _)

private theorem classUnit_eq : classUnit = (zeroIso 0).inv := by
  apply (cancel_mono (zeroIso 0).hom).1
  exact class_coordinate.trans (zeroIso 0).inv_hom_id.symm

private theorem boundary_lift : five ≫ S.f.f 1 =
    (biprod.inr : N ⟶ N ⊞ N) ≫ S.X₂.d 0 1 := by
  change five ≫ biprod.inl = (biprod.inr : N ⟶ N ⊞ N) ≫ bridge
  simp only [bridge, Category.assoc, biprod.inr_snd_assoc]

private def δ : Z.homology 0 ⟶ Z.homology 1 := short_exact.δ 0 1 rfl

private theorem connecting_coordinate : (zeroIso 0).inv ≫ δ ≫ (zeroIso 1).hom = five := by
  have hδ := short_exact.δ_eq 0 1 rfl (𝟙 N) (by simp)
    (biprod.inr : N ⟶ N ⊞ N) (by exact biprod.inr_snd) five boundary_lift 2
      (ComplexShape.next_eq' _ (by rfl))
  let c : N ⟶ Z.cycles 1 :=
    Z.liftCycles (i := 1) five 2 (ComplexShape.next_eq' _ (by rfl)) (by simp)
  have hδ' : classUnit ≫ δ = c ≫ Z.homologyπ 1 :=
    (Category.assoc cycleUnit (Z.homologyπ 0) δ).trans hδ
  have h : classUnit ≫ δ ≫ (zeroIso 1).hom = five := by
    calc
      _ = (classUnit ≫ δ) ≫ (zeroIso 1).hom := (Category.assoc _ _ _).symm
      _ = (c ≫ Z.homologyπ 1) ≫ (zeroIso 1).hom :=
        congrArg (fun f : N ⟶ Z.homology 1 => f ≫ (zeroIso 1).hom) hδ'
      _ = c ≫ Z.iCycles 1 :=
        (Category.assoc c (Z.homologyπ 1) (zeroIso 1).hom).trans
          (congrArg (fun f : Z.cycles 1 ⟶ N => c ≫ f) (zero_projection 1))
      _ = five := Z.liftCycles_i _ _ _ _
  exact (congrArg (fun f : N ⟶ Z.homology 0 => f ≫ δ ≫ (zeroIso 1).hom)
    classUnit_eq.symm).trans h

example : (((zeroIso 0).inv ≫ δ ≫ (zeroIso 1).hom).hom 1) = (5 : ℤ) := by
  rw [connecting_coordinate]
  rfl

example : δ ≠ 0 := by
  intro hzero
  have h : (zeroIso 0).inv ≫ δ ≫ (zeroIso 1).hom = 0 := by
    rw [hzero]
    exact (congrArg (fun f : N ⟶ Z.homology 1 => f ≫ (zeroIso 1).hom)
      (comp_zero (f := (zeroIso 0).inv))).trans
        (zero_comp (f := (zeroIso 1).hom))
  have : (5 : ℤ) = 0 :=
    congrArg (fun f : N ⟶ N => f.hom 1) (connecting_coordinate.symm.trans h)
  norm_num at this

private abbrev singleN : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj N
private def coneUnit : Cocycle singleN (CochainComplex.mappingCone inclusion) 0 :=
  HomologicalComplex.SplitBoundary.originalConeCocycle S splitting 0 (𝟙 N) (by simp)
private def representativeUnit : Cocycle singleN Z 1 :=
  HomologicalComplex.SplitBoundary.representativeCocycle S splitting 0 (𝟙 N) (by simp)
private def coneFirst : Cochain singleN Z 1 :=
  coneUnit.val.comp (CochainComplex.mappingCone.fst inclusion).val rfl
private def coneFirstMap : N ⟶ N := Cochain.fromSingleEquiv (p := 0) (q := 1) rfl coneFirst

private theorem coneFirst_eq : coneFirstMap = -five := by
  have hc : coneFirst = -representativeUnit.val := by
    change (CochainComplex.mappingCone.liftCochain inclusion (-representativeUnit).val
      (HomologicalComplex.SplitBoundary.middleCochain S splitting 0 (𝟙 N)) rfl).comp
        (CochainComplex.mappingCone.fst inclusion).val rfl = -representativeUnit.val
    exact (CochainComplex.mappingCone.liftCochain_fst inclusion
      (-representativeUnit).val
      (HomologicalComplex.SplitBoundary.middleCochain S splitting 0 (𝟙 N)) rfl).trans
      (Cocycle.coe_neg representativeUnit)
  have hr : Cochain.fromSingleEquiv (p := 0) (q := 1) rfl representativeUnit.val =
      representative := by
    dsimp only [representativeUnit, HomologicalComplex.SplitBoundary.representativeCocycle,
      Cocycle.fromSingleMk]
    change Cochain.fromSingleEquiv (X := N) (K := Z) (p := 0) (q := 1) rfl
      (Cochain.fromSingleMk (X := N) (K := Z) representative (zero_add (1 : ℤ))) = representative
    exact Cochain.fromSingleEquiv_fromSingleMk (X := N) (K := Z) representative (zero_add (1 : ℤ))
  let e : Cochain singleN Z 1 ≃+ (N ⟶ N) :=
    Cochain.fromSingleEquiv (X := N) (K := Z) (p := 0) (q := 1) rfl
  have hrep : e representativeUnit.val = representative := hr
  have hneg : e (-representativeUnit.val) = -e representativeUnit.val :=
    e.map_neg representativeUnit.val
  calc
    coneFirstMap = e coneFirst := rfl
    _ = e (-representativeUnit.val) := congrArg e hc
    _ = -e representativeUnit.val := hneg
    _ = -representative := congrArg (fun f : N ⟶ N => -f) hrep
    _ = -five := congrArg (fun f : N ⟶ N => -f) representative_eq

example : coneFirstMap.hom 1 = (-5 : ℤ) := by
  rw [coneFirst_eq]
  rfl

example :
    ((coneUnit.postcomp (CochainComplex.mappingCone.triangle inclusion).mor₃).rightUnshift
      1 rfl) = representativeUnit :=
  HomologicalComplex.SplitBoundary.originalConeCocycle_boundary S splitting 0 (𝟙 N) (by simp)

end MathlibExtTest.SplitBoundaryInteger
