/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.NonnegativeCofreeCycles
public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveResolution
public import MathlibExt.Algebra.Category.ModuleCat.FieldInjective
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum

/-!
# F₂ values in a cofree resolution

The native identity disk tests both augmentation coordinates and the
quotient sign. A degree-two single complex has nonzero second right-derived
cycles₀, computed through the supplied cofree resolution. The same model
also constructs an integer-grid CE record with its actual augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex.Cofree

namespace NonnegativeCofreeTests

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev k := ZMod 2
abbrev C := ModuleCat k
abbrev V : C := ModuleCat.of k k

private lemma vector_neg_self (W : C) (x : W) : -x = x := by
  have h : (-1 : k) = 1 := by decide
  simpa only [neg_one_smul, one_smul] using congrArg (fun r : k => r • x) h

private lemma sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 := by
  induction n with
  | zero => exact Or.inl sign_zero
  | succ n ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [sign_succ, h])
      · exact Or.inl (by rw [sign_succ, h]; simp)

theorem signIso_hom_eq_id (W : C) (n : ℕ) : (signIso W n).hom = 𝟙 W := by
  rcases sign_cases n with h | h
  · simp only [signIso, h, one_smul]
  · simp only [signIso, h, neg_one_zsmul]
    ext x
    exact vector_neg_self W x

abbrev disk : CochainComplex C ℕ :=
  HomologicalComplex.double (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl)

def diskZeroIso : disk.X 0 ≅ V :=
  HomologicalComplex.doubleXIso₀ (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl)

def diskOneIso : disk.X 1 ≅ V :=
  HomologicalComplex.doubleXIso₁ (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl) (by decide)

example : (diskZeroIso.inv ≫ (etaObj disk).f 0 ≫ biprod.fst ≫ diskZeroIso.hom) (1 : k) = 1 := by
  simp [etaObj_f, Category.assoc]

example : (diskZeroIso.inv ≫ (etaObj disk).f 0 ≫ biprod.snd ≫ diskOneIso.hom) (1 : k) = 1 := by
  simp [etaObj_f, disk, diskZeroIso, diskOneIso, HomologicalComplex.double_d,
    Category.assoc]

example : diskZeroIso.inv ≫ (etaObj disk).f 0 ≫ (piObj disk).f 0 = 0 := by
  have h := congrArg (fun f => f.f 0) (etaObj_piObj disk)
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, Category.assoc] using
    congrArg (fun f => diskZeroIso.inv ≫ f) h

example : (diskZeroIso.inv ≫
    (biprod.inl : disk.X 0 ⟶ (obj disk).X 0) ≫ (piObj disk).f 0 ≫ diskOneIso.hom)
      (1 : k) = 1 := by
  norm_num [piObj_f, disk, diskZeroIso, diskOneIso, HomologicalComplex.double_d,
    Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp]

example (r : ℕ) : (signIso V (triangular r)).hom = 𝟙 V := signIso_hom_eq_id V _

abbrev degreeTwoSingle : CochainComplex C ℕ :=
  (HomologicalComplex.single C (ComplexShape.up ℕ) 2).obj V

def actualSecondDerivedIso :
    ((cyclesZeroFunctor (C := C)).rightDerived 2).obj degreeTwoSingle ≅ V :=
  rightDerivedCyclesZeroIso degreeTwoSingle 2 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 2 V

theorem actualSecondDerived_nonzero :
    ¬ IsZero (((cyclesZeroFunctor (C := C)).rightDerived 2).obj degreeTwoSingle) := by
  intro h
  have hz : IsZero V := h.of_iso actualSecondDerivedIso.symm
  have he : (𝟙 V) = 0 := hz.eq_of_src _ _
  have hv : (1 : k) = 0 := by simpa using congrArg (fun f : V ⟶ V => f (1 : k)) he
  exact one_ne_zero hv

abbrev outerSingle : CochainComplex (CochainComplex C ℕ) ℤ :=
  (HomologicalComplex.single (CochainComplex C ℕ) (ComplexShape.up ℤ) 0).obj degreeTwoSingle

def actualCE : CartanEilenbergResolutionInt outerSingle.op :=
  (stepModel (C := C)).ceResolutionInt outerSingle

example (p : ℤ) : (actualCE.homologyAug p).f 0 = homologyMap actualCE.aug p :=
  actualCE.homology_aug_zero p

example (p : ℤ) : (actualCE.boundariesAug p).f 0 = boundariesMap actualCE.aug p :=
  actualCE.boundaries_aug_zero p

example (q : ℤ) : IsZero ((actualCE.bicomplex.X 1).X q) := by
  apply actualCE.col_zero 1 _ q
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 degreeTwoSingle
    1 (by decide)).op

end NonnegativeCofreeTests
