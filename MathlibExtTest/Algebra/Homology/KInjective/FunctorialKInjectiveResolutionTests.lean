/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua
-/
module

import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
meta import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KInjectiveTests

def resolvedComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).obj originalComplex

def resolutionInclusion : originalComplex ⟶ resolvedComplex :=
  (kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).app originalComplex

example : resolvedComplex.IsKInjective := by
  dsimp only [resolvedComplex]
  infer_instance

example : QuasiIso resolutionInclusion :=
  (functorialKInjectiveResolution (ModuleCat.{0} ℤ)).quasiIso originalComplex

example (n : ℤ) : Injective (resolvedComplex.X n) := by
  dsimp only [resolvedComplex]
  infer_instance

example :
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4
        (resolutionInclusion.f 4 rawPoint) = resolutionInclusion.f 4 (2, 6) := by
  have h := congrArg (fun f : originalComplex ⟶ resolvedComplex => f.f 4)
    ((kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).naturality diagonalMap)
  change diagonalMap.f 4 ≫ resolutionInclusion.f 4 = resolutionInclusion.f 4 ≫
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4 at h
  have hlinear := congrArg
    (fun k : originalComplex.X 4 ⟶ resolvedComplex.X 4 => k.hom) h
  simp only [ModuleCat.hom_comp] at hlinear
  have hp := LinearMap.congr_fun hlinear rawPoint
  change (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
    ((resolutionInclusion.f 4).hom rawPoint) = (resolutionInclusion.f 4).hom (2, 6)
  change (resolutionInclusion.f 4).hom ((diagonalMap.f 4).hom rawPoint) =
    (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
      ((resolutionInclusion.f 4).hom rawPoint) at hp
  have hraw : (diagonalMap.f 4).hom rawPoint = (2, 6) := rfl
  rw [hraw] at hp
  exact hp.symm

example : resolutionInclusion.f 2 rawPoint ≠ resolutionInclusion.f 2 (2, 6) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective (resolutionInclusion.f 2)).1
    (kInjectiveResolutionInclusion_f_mono (ModuleCat.{0} ℤ) originalComplex 2)
  have hp : rawPoint = (2, 6) := hinj h
  have hfirst : (1 : ℤ) = 2 := congrArg Prod.fst hp
  norm_num at hfirst

/-- The integral singleton supplies actual nonzero values before taking a resolution. -/
def cellSource : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The identity cone is a nonzero acyclic disk, not a zero-complex test. -/
def cellDisk : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.mappingCone (𝟙 cellSource)

private theorem cellDisk_acyclic : cellDisk.Acyclic :=
  HomologicalComplex.acyclic_of_homotopy_id_zero
    (CochainComplex.mappingCone.homotopyToZeroOfId cellSource)

private theorem cellSource_zero_not_isZero : ¬ IsZero (cellSource.X 0) := by
  intro hz
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    hz.of_iso (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have hid : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := hZ.eq_of_src _ _
  have hvalue := ConcreteCategory.congr_hom hid (1 : ℤ)
  norm_num at hvalue

private theorem cellDisk_not_isZero : ¬ IsZero cellDisk := by
  intro hz
  have hzero : IsZero (cellDisk.X 0) :=
    (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero hz
  have hin : (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0 = 0 :=
    hzero.eq_of_tgt _ _
  have hid : 𝟙 (cellSource.X 0) = 0 := by
    rw [← CochainComplex.mappingCone.inr_f_snd_v (𝟙 cellSource) 0, hin, zero_comp]
  exact cellSource_zero_not_isZero ((IsZero.iff_id_eq_zero _).2 hid)

/-- The coefficient map doubles the actual integral disk. On the singleton summand it
sends the raw integer `1` to `2` before the cell attachment or resolution comparison. -/
def diskDouble : cellDisk ⟶ cellDisk := (𝟙 cellDisk) + (𝟙 cellDisk)

private theorem diskDouble_not_zero : diskDouble ≠ 0 := by
  intro h
  have hdegree := congrArg (fun f : cellDisk ⟶ cellDisk => f.f 0) h
  let e : cellSource.X 0 ≅ ModuleCat.of ℤ ℤ := by
    change ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).X 0 ≅ ModuleCat.of ℤ ℤ
    exact HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
  have hraw := congrArg (fun f => e.inv ≫
    (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0 ≫ f ≫
    (CochainComplex.mappingCone.snd (𝟙 cellSource)).v 0 0 (add_zero 0) ≫ e.hom) hdegree
  let inclusion : cellSource.X 0 ⟶ cellDisk.X 0 :=
    (CochainComplex.mappingCone.inr (𝟙 cellSource)).f 0
  let projection : cellDisk.X 0 ⟶ cellSource.X 0 :=
    (CochainComplex.mappingCone.snd (𝟙 cellSource)).v 0 0 (add_zero 0)
  have hsplit : inclusion ≫ projection = 𝟙 (cellSource.X 0) :=
    CochainComplex.mappingCone.inr_f_snd_v (𝟙 cellSource) 0
  have htwo : (𝟙 (ModuleCat.of ℤ ℤ)) + (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
    have hid : e.inv ≫ inclusion ≫ projection ≫ e.hom = 𝟙 (ModuleCat.of ℤ ℤ) := by
      calc
        _ = e.inv ≫ (inclusion ≫ projection) ≫ e.hom := by
          simp only [Category.assoc]
        _ = e.inv ≫ 𝟙 (cellSource.X 0) ≫ e.hom :=
          congrArg (fun q => e.inv ≫ q ≫ e.hom) hsplit
        _ = e.inv ≫ e.hom := by simp only [Category.id_comp]
        _ = _ := e.inv_hom_id
    have hsum : e.inv ≫ inclusion ≫ (diskDouble.f 0) ≫ projection ≫ e.hom =
        𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) := by
      dsimp only [diskDouble]
      rw [HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
      calc
        _ = (e.inv ≫ inclusion ≫ projection ≫ e.hom) +
            (e.inv ≫ inclusion ≫ projection ≫ e.hom) := by
          simp only [Preadditive.comp_add, Preadditive.add_comp,
            Category.id_comp, Category.comp_id]
        _ = _ := congrArg (fun q => q + q) hid
    have hraw' : e.inv ≫ inclusion ≫ (diskDouble.f 0) ≫ projection ≫ e.hom =
        e.inv ≫ inclusion ≫ (0 : cellDisk.X 0 ⟶ cellDisk.X 0) ≫ projection ≫ e.hom := by
      exact hraw
    calc
      𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) = _ := hsum.symm
      _ = _ := hraw'
      _ = 0 := by simp only [Limits.comp_zero, Limits.zero_comp]
  have hvalue := ConcreteCategory.congr_hom htwo (1 : ℤ)
  norm_num at hvalue

/-- The singleton family of actual disks gives the native cone-attachment step. -/
def diskCellAttachment : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.killMapsObjectFunctor (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk)).obj cellDisk

def diskCellInclusion : cellDisk ⟶ diskCellAttachment :=
  (CochainComplex.killMapsObjectInclusion (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk)).app cellDisk

example : ¬ IsZero cellDisk ∧ diskDouble ≠ 0 :=
  ⟨cellDisk_not_isZero, diskDouble_not_zero⟩

example : QuasiIso diskCellInclusion :=
  CochainComplex.killMapsObjectInclusion_quasiIso (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk) (fun _ => cellDisk_acyclic) cellDisk

-- The contractible disk gives a smoke test of the map-killing API.
-- The nonsplit acyclic client below checks a map whose homotopy class was nonzero.
example : homotopic (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    (diskDouble ≫ diskCellInclusion) 0 :=
  CochainComplex.killMapsObjectInclusion_kills_map (ModuleCat.{0} ℤ) Unit
    (fun _ => cellDisk) cellDisk () diskDouble

example : MorphismProperty.IsStableUnderFilteredColimits.{0, 0}
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by
  infer_instance

private abbrev integerObject : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev residueObject : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The nonsplit integral sequence has multiplication by two followed by reduction modulo two. -/
private def doubleInt : integerObject ⟶ integerObject :=
  ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

private def modTwo : integerObject ⟶ residueObject :=
  ModuleCat.ofHom {
    toFun := fun x => (x : ZMod 2)
    map_add' := Int.cast_add
    map_smul' := fun n x => by
      change (Int.castAddHom (ZMod 2)) (n • x) =
        n • (Int.castAddHom (ZMod 2)) x
      simp only [map_zsmul] }

private theorem raw_modTwo_one : modTwo (1 : ℤ) = (1 : ZMod 2) := rfl

private theorem raw_modTwo_one_nonzero : modTwo (1 : ℤ) ≠ 0 := by
  rw [raw_modTwo_one]
  norm_num

private theorem doubleInt_comp_modTwo : doubleInt ≫ modTwo = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun (x : ℤ) => ?_)
  change ((2 * x : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  have htwo : (2 : ZMod 2) = 0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_self 2)
  simp only [Int.cast_ofNat, htwo, zero_mul]

open scoped ZeroObject in
private def nonsplitTerm (n : ℤ) : ModuleCat.{0} ℤ :=
  if n = 0 then integerObject else
    if n = 1 then integerObject else
      if n = 2 then residueObject else 0

private def nonsplitDifferential (n : ℤ) : nonsplitTerm n ⟶ nonsplitTerm (n + 1) := by
  by_cases h0 : n = 0
  · subst n
    change integerObject ⟶ integerObject
    exact doubleInt
  by_cases h1 : n = 1
  · subst n
    change integerObject ⟶ residueObject
    exact modTwo
  exact 0

private theorem nonsplitDifferential_sq (n : ℤ) :
    nonsplitDifferential n ≫ nonsplitDifferential (n + 1) = 0 := by
  by_cases h0 : n = 0
  · subst n
    change doubleInt ≫ modTwo = 0
    exact doubleInt_comp_modTwo
  by_cases h1 : n = 1
  · subst n
    simp [nonsplitDifferential]
  simp [nonsplitDifferential, h0, h1]

/-- The actual three-term acyclic complex `ℤ --2--> ℤ --> ℤ/2`, with zero terms elsewhere. -/
def nonsplitAcyclicComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of nonsplitTerm nonsplitDifferential nonsplitDifferential_sq

private theorem nonsplit_d_zero : nonsplitAcyclicComplex.d 0 1 = doubleInt := by
  change CochainComplex.of.d nonsplitTerm nonsplitDifferential 0 (0 + 1) = doubleInt
  rw [CochainComplex.of_d]
  rfl

private theorem nonsplit_d_one : nonsplitAcyclicComplex.d 1 2 = modTwo := by
  change CochainComplex.of.d nonsplitTerm nonsplitDifferential 1 (1 + 1) = modTwo
  rw [CochainComplex.of_d]
  rfl

private theorem nonsplit_d_two : nonsplitAcyclicComplex.d 2 3 = 0 := by
  change CochainComplex.of.d nonsplitTerm nonsplitDifferential 2 (2 + 1) = 0
  rw [CochainComplex.of_d]
  simp [nonsplitDifferential]

private theorem nonsplitAcyclicComplex_acyclic : nonsplitAcyclicComplex.Acyclic := by
  intro n
  by_cases h0 : n = 0
  · subst n
    rw [HomologicalComplex.exactAt_iff' nonsplitAcyclicComplex
      (i := (-1)) (j := 0) (k := 1) (by simp) (by simp)]
    dsimp [nonsplitAcyclicComplex, nonsplitTerm, nonsplitDifferential,
      HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', CochainComplex.of.d]
    apply (ShortComplex.moduleCat_exact_iff _).2
    refine fun (x : ℤ) hx => ?_
    have hxadd : x + x = 0 := by simpa [doubleInt, two_smul] using hx
    have hxmul : (2 : ℤ) * x = 0 := by simpa only [two_mul] using hxadd
    have hx0 : x = 0 := (mul_eq_zero.mp hxmul).resolve_left (by norm_num)
    subst x
    exact ⟨0, by simp⟩
  by_cases h1 : n = 1
  · subst n
    rw [HomologicalComplex.exactAt_iff' nonsplitAcyclicComplex
      (i := 0) (j := 1) (k := 2) (by simp) (by simp)]
    dsimp [nonsplitAcyclicComplex, nonsplitTerm, nonsplitDifferential,
      HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', CochainComplex.of.d]
    apply (ShortComplex.moduleCat_exact_iff _).2
    refine fun (x : ℤ) hx => ?_
    change (x : ZMod 2) = 0 at hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
    exact ⟨y, by simpa [doubleInt, two_smul, two_mul] using hy.symm⟩
  by_cases h2 : n = 2
  · subst n
    rw [HomologicalComplex.exactAt_iff' nonsplitAcyclicComplex
      (i := 1) (j := 2) (k := 3) (by simp) (by simp)]
    dsimp [nonsplitAcyclicComplex, nonsplitTerm, nonsplitDifferential,
      HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', CochainComplex.of.d]
    apply (ShortComplex.moduleCat_exact_iff _).2
    refine fun (x : ZMod 2) hx => ?_
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨y, by simpa [modTwo] using hy⟩
  apply HomologicalComplex.ExactAt.of_isZero
  simpa [nonsplitAcyclicComplex, nonsplitTerm, h0, h1, h2] using
    (isZero_zero (ModuleCat.{0} ℤ))

private theorem zmodTwoToInt_zero (g : residueObject ⟶ integerObject) : g = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun (x : ZMod 2) => ?_)
  have htwo : (2 : ZMod 2) = 0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_self 2)
  have hx : x + x = 0 := by
    calc
      x + x = (2 : ZMod 2) * x := (two_mul x).symm
      _ = 0 := by rw [htwo, zero_mul]
  have hadd : g.hom x + g.hom x = 0 := by
    rw [← g.hom.map_add, hx, map_zero]
  have hg : (2 : ℤ) * g.hom x = 0 := by simpa only [two_mul] using hadd
  exact (mul_eq_zero.mp hg).resolve_left (by norm_num)

private theorem nonsplitIdentity_not_nullHomotopic :
    ¬ Nonempty (Homotopy (𝟙 nonsplitAcyclicComplex) 0) := by
  rintro ⟨h⟩
  have hcomponent := h.comm 2
  have hback : h.hom 2 1 = 0 := by
    change (h.hom 2 1 : residueObject ⟶ integerObject) = 0
    exact zmodTwoToInt_zero _
  rw [_root_.dNext_eq h.hom
      (show (ComplexShape.up ℤ).Rel 2 3 by simp),
    _root_.prevD_eq h.hom
      (show (ComplexShape.up ℤ).Rel 1 2 by simp)] at hcomponent
  have hzeroX : 𝟙 (nonsplitAcyclicComplex.X 2) = 0 := by
    simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f, nonsplit_d_two,
      zero_comp, hback, zero_add, add_zero] using hcomponent
  let e : nonsplitAcyclicComplex.X 2 ≅ residueObject :=
    eqToIso (by simp [nonsplitAcyclicComplex, nonsplitTerm])
  have hezero : e.hom = 0 := by
    calc
      e.hom = 𝟙 (nonsplitAcyclicComplex.X 2) ≫ e.hom := by simp
      _ = 0 := by rw [hzeroX, zero_comp]
  have hzero : 𝟙 residueObject = 0 := by
    calc
      𝟙 residueObject = e.inv ≫ e.hom := e.inv_hom_id.symm
      _ = 0 := by rw [hezero, comp_zero]
  have hvalue := ConcreteCategory.congr_hom hzero (1 : ZMod 2)
  norm_num at hvalue

private def nonsplitAttachment : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (CochainComplex.killMapsObjectFunctor (ModuleCat.{0} ℤ) Unit
    (fun _ => nonsplitAcyclicComplex)).obj nonsplitAcyclicComplex

private def nonsplitAttachmentUnit : nonsplitAcyclicComplex ⟶ nonsplitAttachment :=
  (CochainComplex.killMapsObjectInclusion (ModuleCat.{0} ℤ) Unit
    (fun _ => nonsplitAcyclicComplex)).app nonsplitAcyclicComplex

example : modTwo (1 : ℤ) ≠ 0 ∧ nonsplitAcyclicComplex.Acyclic ∧
    ¬ Nonempty (Homotopy (𝟙 nonsplitAcyclicComplex) 0) :=
  ⟨raw_modTwo_one_nonzero, nonsplitAcyclicComplex_acyclic,
    nonsplitIdentity_not_nullHomotopic⟩

example : QuasiIso nonsplitAttachmentUnit :=
  CochainComplex.killMapsObjectInclusion_quasiIso (ModuleCat.{0} ℤ) Unit
    (fun _ => nonsplitAcyclicComplex) (fun _ => nonsplitAcyclicComplex_acyclic)
    nonsplitAcyclicComplex

example : homotopic (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    ((𝟙 nonsplitAcyclicComplex) ≫ nonsplitAttachmentUnit) 0 :=
  CochainComplex.killMapsObjectInclusion_kills_map (ModuleCat.{0} ℤ) Unit
    (fun _ => nonsplitAcyclicComplex) nonsplitAcyclicComplex () (𝟙 _)

end CochainComplex.KInjectiveTests
