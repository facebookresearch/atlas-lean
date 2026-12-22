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
public import Mathlib.Algebra.Homology.Additive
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
private abbrev X := S.X 0
private abbrev twiceX : X ⟶ X := f.f 0
private abbrev φ := HomologicalComplex.mappingCylinder.arrow f
private abbrev K : ChainComplex C ℕ := HomologicalComplex.homotopyCofiber φ

private lemma no_degree_below_zero :
    ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp

private def coordinate₀ : K.X 0 ⟶ X ⊞ X :=
  HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ (biprodXIso S S 0).hom

private def reader₀ : K.X 0 ⟶ X := coordinate₀ ≫ biprod.desc twiceX (𝟙 X)

private def rawSource₀ : X ⟶ K.X 0 :=
  (HomologicalComplex.mappingCylinder.source f).f 0

private def rawTarget₀ : X ⟶ K.X 0 :=
  (HomologicalComplex.mappingCylinder.target f).f 0

private def rawGenerator₁ : X ⟶ K.X 1 :=
  HomologicalComplex.homotopyCofiber.inlX φ 0 1 (by simp)

private def generatorReader₁ : K.X 1 ⟶ X :=
  HomologicalComplex.homotopyCofiber.fstX φ 1 0 (by simp)

private lemma twiceX_value (n : ℤ) : twiceX.hom n = 2 * n := by
  calc
    twiceX.hom n = twice.hom n := by
      simpa only [twiceX, f] using
        congrArg (fun a : Z ⟶ Z => a.hom n) (ChainComplex.single₀_map_f_zero twice)
    _ = 2 * n := by simp [twice, smul_eq_mul]

private lemma rawSource_coordinate : rawSource₀ ≫ coordinate₀ = biprod.inl := by
  have h : (biprod.inl : S ⟶ S ⊞ S).f 0 ≫ (biprodXIso S S 0).hom =
      (biprod.inl : X ⟶ X ⊞ X) := by
    rw [← inl_biprodXIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs : rawSource₀ = (biprod.inl : S ⟶ S ⊞ S).f 0 ≫
      HomologicalComplex.homotopyCofiber.inrX φ 0 := rfl
  rw [hs, coordinate₀, Category.assoc,
    HomologicalComplex.homotopyCofiber.inrX_sndX_assoc]
  exact h

private lemma rawTarget_coordinate : rawTarget₀ ≫ coordinate₀ = biprod.inr := by
  have h : (biprod.inr : S ⟶ S ⊞ S).f 0 ≫ (biprodXIso S S 0).hom =
      (biprod.inr : X ⟶ X ⊞ X) := by
    rw [← inr_biprodXIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ht : rawTarget₀ = (biprod.inr : S ⟶ S ⊞ S).f 0 ≫
      HomologicalComplex.homotopyCofiber.inrX φ 0 := rfl
  rw [ht, coordinate₀, Category.assoc,
    HomologicalComplex.homotopyCofiber.inrX_sndX_assoc]
  exact h

private lemma defining_arrow_coordinates :
    φ.f 0 ≫ (biprodXIso S S 0).hom = biprod.lift (𝟙 X) (-twiceX) := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprodXIso_hom_fst, φ,
      HomologicalComplex.mappingCylinder.arrow, biprod_lift_fst_f,
      HomologicalComplex.id_f, biprod.lift_fst]
  · simp only [Category.assoc, biprodXIso_hom_snd, φ,
      HomologicalComplex.mappingCylinder.arrow, biprod_lift_snd_f,
      neg_f_apply, twiceX, biprod.lift_snd]

private lemma raw_differential_coordinates :
    rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ = biprod.lift (𝟙 X) (-twiceX) := by
  have hd := HomologicalComplex.homotopyCofiber.inlX_d' φ 1 0
    (by simp) no_degree_below_zero
  have h := congrArg (fun a => a ≫ coordinate₀) hd
  simpa only [rawGenerator₁, coordinate₀, homotopyCofiber_d, Category.assoc,
    HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
    defining_arrow_coordinates] using h

private lemma rawGenerator_reader : rawGenerator₁ ≫ generatorReader₁ = 𝟙 X :=
  HomologicalComplex.homotopyCofiber.inlX_fstX φ 0 1 (by simp)

private lemma rawSource_reader : rawSource₀ ≫ reader₀ = twiceX := by
  rw [reader₀, ← Category.assoc, rawSource_coordinate, biprod.inl_desc]

private lemma rawTarget_reader : rawTarget₀ ≫ reader₀ = 𝟙 X := by
  rw [reader₀, ← Category.assoc, rawTarget_coordinate, biprod.inr_desc]

private lemma single_degree_one_zero : IsZero (S.X 1) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by omega)

private lemma endpoint_differential_zero : (S ⊞ S).d 1 0 = 0 := by
  have h : IsZero (S.X 1 ⊞ S.X 1) :=
    (biprod_isZero_iff (S.X 1) (S.X 1)).mpr
      ⟨single_degree_one_zero, single_degree_one_zero⟩
  have h' : IsZero ((S ⊞ S).X 1) := h.of_iso (biprodXIso S S 1)
  exact h'.eq_of_src _ _

private lemma defining_arrow_reader_zero :
    φ.f 0 ≫ (biprodXIso S S 0).hom ≫ biprod.desc twiceX (𝟙 X) = 0 := by
  rw [← Category.assoc, defining_arrow_coordinates, biprod.lift_desc]
  simp

private lemma differential_reader_zero : K.d 1 0 ≫ reader₀ = 0 := by
  have hd := HomologicalComplex.homotopyCofiber.d_sndX φ 1 0 (by simp)
  have h := congrArg (fun a => a ≫ (biprodXIso S S 0).hom ≫
    biprod.desc twiceX (𝟙 X)) hd
  simpa only [reader₀, coordinate₀, homotopyCofiber_d, Category.assoc,
    Preadditive.add_comp, defining_arrow_reader_zero,
    endpoint_differential_zero, comp_zero, zero_comp, add_zero] using h

private lemma degree_zero_differential_zero : K.d 0 0 = 0 :=
  K.shape 0 0 (by simp)

private def rawTargetCycles : X ⟶ K.cycles 0 :=
  K.liftCycles rawTarget₀ 0 (by simp) (by
    rw [degree_zero_differential_zero, comp_zero])

private def rawHomologyClass : X ⟶ K.homology 0 :=
  rawTargetCycles ≫ K.homologyπ 0

private def homologyReader : K.homology 0 ⟶ X :=
  (K.homologyIsCokernel (i := 1) (j := 0) (by simp)).desc
    (CokernelCofork.ofπ (K.iCycles 0 ≫ reader₀) (by
      rw [← Category.assoc, HomologicalComplex.toCycles_i]
      exact differential_reader_zero))

private lemma homologyReader_π :
    K.homologyπ 0 ≫ homologyReader = K.iCycles 0 ≫ reader₀ := by
  dsimp only [homologyReader]
  exact Cofork.IsColimit.π_desc _

private lemma rawHomologyClass_reader : rawHomologyClass ≫ homologyReader = 𝟙 X := by
  rw [rawHomologyClass, Category.assoc, homologyReader_π, ← Category.assoc]
  simp only [rawTargetCycles, HomologicalComplex.liftCycles_i, rawTarget_reader]

private lemma endpoint_desc_coordinates :
    (biprod.desc f (𝟙 S)).f 0 =
      (biprodXIso S S 0).hom ≫ biprod.desc twiceX (𝟙 X) := by
  apply (cancel_epi (biprodXIso S S 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · rw [inl_biprodXIso_inv_assoc, biprod_inl_desc_f, biprod.inl_desc]
  · rw [inr_biprodXIso_inv_assoc, biprod_inr_desc_f, biprod.inr_desc]
    rfl

private lemma computed_projection_zero :
    (HomologicalComplex.mappingCylinder.projection f).f 0 = reader₀ := by
  have hp : HomologicalComplex.homotopyCofiber.inrX φ 0 ≫
      (HomologicalComplex.mappingCylinder.projection f).f 0 =
        (biprod.desc f (𝟙 S)).f 0 :=
    HomologicalComplex.homotopyCofiber.inrX_desc_f φ
      (biprod.desc f (𝟙 S)) (HomologicalComplex.mappingCylinder.projectionHomotopy f) 0
  have hpre : HomologicalComplex.homotopyCofiber.inrX φ 0 ≫
      (HomologicalComplex.mappingCylinder.projection f).f 0 =
        HomologicalComplex.homotopyCofiber.inrX φ 0 ≫ reader₀ := by
    rw [hp, endpoint_desc_coordinates]
    simp only [reader₀, coordinate₀, Category.assoc,
      HomologicalComplex.homotopyCofiber.inrX_sndX_assoc]
  have h := congrArg (fun a =>
    HomologicalComplex.homotopyCofiber.sndX φ 0 ≫ a) hpre
  simpa only [← Category.assoc,
    HomologicalComplex.homotopyCofiber.sndX_inrX φ 0 no_degree_below_zero,
    Category.id_comp] using h

example : (generatorReader₁.hom (rawGenerator₁.hom 1)) = (1 : ℤ) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
      congrArg (fun a => a.hom 1) rawGenerator_reader

example : (rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ ≫ biprod.fst).hom 1 = (1 : ℤ) := by
  have h := congrArg (fun a => a ≫ (biprod.fst : X ⊞ X ⟶ X))
    raw_differential_coordinates
  simpa only [Category.assoc, biprod.lift_fst,
    ModuleCat.hom_id, LinearMap.id_apply] using congrArg (fun a => a.hom 1) h

example : (rawGenerator₁ ≫ K.d 1 0 ≫ coordinate₀ ≫ biprod.snd).hom 1 = (-2 : ℤ) := by
  have h := congrArg (fun a => a ≫ (biprod.snd : X ⊞ X ⟶ X))
    raw_differential_coordinates
  simpa only [Category.assoc, biprod.lift_snd, ModuleCat.hom_neg,
    LinearMap.neg_apply, twiceX_value, mul_one] using congrArg (fun a => a.hom 1) h

example : reader₀.hom (rawSource₀.hom 1) = (2 : ℤ) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, twiceX_value, mul_one] using
    congrArg (fun a => a.hom 1) rawSource_reader

example : reader₀.hom (rawTarget₀.hom 1) = (1 : ℤ) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
      congrArg (fun a => a.hom 1) rawTarget_reader

example : rawGenerator₁.hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => generatorReader₁.hom x) h
  have hr : generatorReader₁.hom (rawGenerator₁.hom 1) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using
        congrArg (fun a => a.hom 1) rawGenerator_reader
  rw [hr, map_zero] at hv
  norm_num at hv

example : rawHomologyClass.hom 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun x => homologyReader.hom x) h
  have hr : homologyReader.hom (rawHomologyClass.hom 1) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using
        congrArg (fun a => a.hom 1) rawHomologyClass_reader
  rw [hr, map_zero] at hv
  norm_num at hv

example : homologyReader.hom (rawHomologyClass.hom 1) = (1 : ℤ) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
      congrArg (fun a => a.hom 1) rawHomologyClass_reader

example : (HomologicalComplex.mappingCylinder.projection f).f 0 = reader₀ :=
  computed_projection_zero

example : ((HomologicalComplex.mappingCylinder.projection f).f 0).hom
    (rawSource₀.hom 1) = (2 : ℤ) := by
  rw [computed_projection_zero]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, twiceX_value, mul_one] using
    congrArg (fun a => a.hom 1) rawSource_reader

example : QuasiIso (HomologicalComplex.mappingCylinder.projection f) :=
  HomologicalComplex.mappingCylinder.projection_quasiIso f
    (fun j : ℕ => ⟨j + 1, by simp⟩)

example : QuasiIso (HomologicalComplex.mappingCylinder.target f) :=
  HomologicalComplex.mappingCylinder.target_quasiIso f
    (fun j : ℕ => ⟨j + 1, by simp⟩)

end MathlibExtTest.MappingCylinderInteger
