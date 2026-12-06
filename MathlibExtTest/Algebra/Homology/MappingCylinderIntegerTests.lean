/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.MappingCylinderQuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer coordinates and homology of a nonidentity mapping cylinder

The source and target are integer complexes supported in degree zero, and
the map multiplies by two. Native cofiber coordinates give the differential
`n ↦ (n,−2n)` and the reader `(a,b) ↦ 2a+b`. The reader kills all boundaries
and reads the target class as one, proving that the actual degree-zero
homology is nonzero before the mapping-cylinder comparison is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.MappingCylinderInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private def twice : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private abbrev S : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private def f : S ⟶ S := (ChainComplex.single₀ C).map twice
private abbrev φ := HomologicalComplex.mappingCylinder.arrow f
private abbrev K : ChainComplex C ℕ := HomologicalComplex.mappingCylinder f

private lemma no_degree_below_zero :
    ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp

private def coordinate₀ : K.X 0 ⟶ Z ⊞ Z :=
  HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ (biprodXIso S S 0).hom

private def reader₀ : K.X 0 ⟶ Z := coordinate₀ ≫ biprod.desc twice (𝟙 Z)

private def rawSource₀ : Z ⟶ K.X 0 :=
  (HomologicalComplex.mappingCylinder.source f).f 0

private def rawTarget₀ : Z ⟶ K.X 0 :=
  (HomologicalComplex.mappingCylinder.target f).f 0

private def rawGenerator₁ : Z ⟶ K.X 1 :=
  HomologicalComplex.homotopyCofiber.inlX φ 0 1 (by simp)

private def generatorReader₁ : K.X 1 ⟶ Z :=
  HomologicalComplex.homotopyCofiber.fstX φ 1 0 (by simp)

private lemma rawSource_coordinate : rawSource₀ ≫ coordinate₀ = biprod.inl := by
  have h : (biprod.inl : S ⟶ S ⊞ S).f 0 ≫ (biprodXIso S S 0).hom =
      (biprod.inl : Z ⟶ Z ⊞ Z) := by
    rw [← inl_biprodXIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [rawSource₀, coordinate₀, HomologicalComplex.mappingCylinder.source,
    HomologicalComplex.comp_f, HomologicalComplex.homotopyCofiber.inr_f,
    Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX_assoc] using h

private lemma rawTarget_coordinate : rawTarget₀ ≫ coordinate₀ = biprod.inr := by
  have h : (biprod.inr : S ⟶ S ⊞ S).f 0 ≫ (biprodXIso S S 0).hom =
      (biprod.inr : Z ⟶ Z ⊞ Z) := by
    rw [← inr_biprodXIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [rawTarget₀, coordinate₀, HomologicalComplex.mappingCylinder.target,
    HomologicalComplex.comp_f, HomologicalComplex.homotopyCofiber.inr_f,
    Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX_assoc] using h

private lemma defining_arrow_coordinates :
    φ.f 0 ≫ (biprodXIso S S 0).hom = biprod.lift (𝟙 Z) (-twice) := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprodXIso_hom_fst, φ,
      HomologicalComplex.mappingCylinder.arrow, biprod_lift_fst_f,
      HomologicalComplex.id_f, biprod.lift_fst]
  · simp only [Category.assoc, biprodXIso_hom_snd, φ,
      HomologicalComplex.mappingCylinder.arrow, biprod_lift_snd_f, biprod.lift_snd]
    change -(f.f 0) = -twice
    rw [f, ChainComplex.single₀_map_f_zero]

private lemma raw_differential_coordinates :
    rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ = biprod.lift (𝟙 Z) (-twice) := by
  have hd := HomologicalComplex.homotopyCofiber.inlX_d' φ 1 0
    (by simp) no_degree_below_zero
  have h := congrArg (fun a => a ≫ coordinate₀) hd
  simpa only [rawGenerator₁, coordinate₀, homotopyCofiber_d, Category.assoc,
    HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
    defining_arrow_coordinates] using h

private lemma rawGenerator_reader : rawGenerator₁ ≫ generatorReader₁ = 𝟙 Z :=
  HomologicalComplex.homotopyCofiber.inlX_fstX φ 0 1 (by simp)

private lemma rawSource_reader : rawSource₀ ≫ reader₀ = twice := by
  rw [reader₀, ← Category.assoc, rawSource_coordinate, biprod.inl_desc]

private lemma rawTarget_reader : rawTarget₀ ≫ reader₀ = 𝟙 Z := by
  rw [reader₀, ← Category.assoc, rawTarget_coordinate, biprod.inr_desc]

private lemma single_degree_one_zero : IsZero (S.X 1) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by omega)

private lemma endpoint_differential_zero : (S ⊞ S).d 1 0 = 0 := by
  have h : IsZero (S.X 1 ⊞ S.X 1) :=
    biprod_isZero_iff.mpr ⟨single_degree_one_zero, single_degree_one_zero⟩
  have h' : IsZero ((S ⊞ S).X 1) := h.of_iso (biprodXIso S S 1)
  exact h'.eq_of_src _ _

private lemma defining_arrow_reader_zero :
    φ.f 0 ≫ (biprodXIso S S 0).hom ≫ biprod.desc twice (𝟙 Z) = 0 := by
  rw [defining_arrow_coordinates, biprod.lift_desc]
  simp

private lemma differential_reader_zero : K.d 1 0 ≫ reader₀ = 0 := by
  have hd := HomologicalComplex.homotopyCofiber.d_sndX φ 1 0 (by simp)
  have h := congrArg (fun a => a ≫ (biprodXIso S S 0).hom ≫
    biprod.desc twice (𝟙 Z)) hd
  simpa only [reader₀, coordinate₀, homotopyCofiber_d, Category.assoc,
    Preadditive.add_comp, defining_arrow_reader_zero,
    endpoint_differential_zero, comp_zero, zero_comp, add_zero] using h

private lemma degree_zero_differential_zero : K.d 0 0 = 0 := by
  exact K.shape 0 0 (by simp)

private abbrev sc₀ : ShortComplex C := K.sc 0

private def rawTargetCycles : Z ⟶ sc₀.cycles :=
  sc₀.liftCycles rawTarget₀ (by
    change rawTarget₀ ≫ K.d 0 0 = 0
    rw [degree_zero_differential_zero, comp_zero])

private def rawHomologyClass : Z ⟶ K.homology 0 :=
  rawTargetCycles ≫ sc₀.homologyπ

private def homologyReader : K.homology 0 ⟶ Z :=
  sc₀.descHomology (sc₀.iCycles ≫ reader₀) (by
    rw [← Category.assoc, sc₀.toCycles_i]
    change K.d 1 0 ≫ reader₀ = 0
    exact differential_reader_zero)

private lemma rawHomologyClass_reader : rawHomologyClass ≫ homologyReader = 𝟙 Z := by
  simp only [rawHomologyClass, homologyReader, Category.assoc,
    ShortComplex.π_descHomology, rawTargetCycles,
    ShortComplex.liftCycles_i_assoc, rawTarget_reader]

private lemma endpoint_desc_coordinates :
    (biprod.desc f (𝟙 S)).f 0 =
      (biprodXIso S S 0).hom ≫ biprod.desc twice (𝟙 Z) := by
  apply (cancel_epi (biprodXIso S S 0).inv).1
  apply biprod.hom_ext'
  · simp only [← Category.assoc, inl_biprodXIso_inv_assoc,
      biprod_inl_desc_f, f, ChainComplex.single₀_map_f_zero,
      Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_desc]
  · simp only [← Category.assoc, inr_biprodXIso_inv_assoc,
      biprod_inr_desc_f, HomologicalComplex.id_f,
      Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_desc]

private lemma computed_projection_zero :
    (HomologicalComplex.mappingCylinder.projection f).f 0 = reader₀ := by
  have hpre : HomologicalComplex.homotopyCofiber.inrX φ 0 ≫
      (HomologicalComplex.mappingCylinder.projection f).f 0 =
      HomologicalComplex.homotopyCofiber.inrX φ 0 ≫ reader₀ := by
    rw [HomologicalComplex.mappingCylinder.inrX_projection,
      endpoint_desc_coordinates]
    simp only [reader₀, coordinate₀, Category.assoc,
      HomologicalComplex.homotopyCofiber.inrX_sndX_assoc]
  have h := congrArg (fun a =>
    HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ a) hpre
  simpa only [← Category.assoc,
    HomologicalComplex.homotopyCofiber.sndX_inrX φ 0 no_degree_below_zero,
    Category.id_comp] using h

example : (generatorReader₁.hom (rawGenerator₁.hom 1)) = (1 : ℤ) :=
  congrArg (fun a => a.hom 1) rawGenerator_reader

example : (rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ ≫ biprod.fst).hom 1 = (1 : ℤ) := by
  have h := congrArg (fun a => a ≫ (biprod.fst : Z ⊞ Z ⟶ Z))
    raw_differential_coordinates
  simpa only [Category.assoc, biprod.lift_fst] using congrArg (fun a => a.hom 1) h

example : (rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ ≫ biprod.snd).hom 1 = (-2 : ℤ) := by
  have h := congrArg (fun a => a ≫ (biprod.snd : Z ⊞ Z ⟶ Z))
    raw_differential_coordinates
  simpa only [Category.assoc, biprod.lift_snd] using congrArg (fun a => a.hom 1) h

example : reader₀.hom (rawSource₀.hom 1) = (2 : ℤ) :=
  congrArg (fun a => a.hom 1) rawSource_reader

example : reader₀.hom (rawTarget₀.hom 1) = (1 : ℤ) :=
  congrArg (fun a => a.hom 1) rawTarget_reader

example : rawGenerator₁.hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => generatorReader₁.hom x) h
  have hr := congrArg (fun a => a.hom 1) rawGenerator_reader
  rw [hr, map_zero] at hv
  norm_num at hv

example : rawHomologyClass.hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => homologyReader.hom x) h
  have hr := congrArg (fun a => a.hom 1) rawHomologyClass_reader
  rw [hr, map_zero] at hv
  norm_num at hv

example : homologyReader.hom (rawHomologyClass.hom 1) = (1 : ℤ) :=
  congrArg (fun a => a.hom 1) rawHomologyClass_reader

example : (HomologicalComplex.mappingCylinder.projection f).f 0 = reader₀ :=
  computed_projection_zero

example : ((HomologicalComplex.mappingCylinder.projection f).f 0).hom
    (rawSource₀.hom 1) = (2 : ℤ) := by
  rw [computed_projection_zero]
  exact congrArg (fun a => a.hom 1) rawSource_reader

example : QuasiIso (HomologicalComplex.mappingCylinder.projection f) :=
  HomologicalComplex.mappingCylinder.projection_quasiIso f
    (fun j : ℕ => ⟨j + 1, by simp⟩)

example : QuasiIso (HomologicalComplex.mappingCylinder.target f) :=
  HomologicalComplex.mappingCylinder.target_quasiIso f
    (fun j : ℕ => ⟨j + 1, by simp⟩)

end MathlibExtTest.MappingCylinderInteger
