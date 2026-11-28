/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.TensorCollapse
public import MathlibExt.Algebra.Homology.CartanEilenberg.Existence
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A nonflat first factor in the tensor-collapse comparison

The first complex has `ZMod 2` in every degree and zero differential; the second has integer
modules. An actual Cartan–Eilenberg resolution supplies a lift of three. The finite
antidiagonal resolution contains its tensor with the class of one, detected as one modulo two.

The canonical pairing preserves this nonzero term because its actual comparison is an
isomorphism. The inverse of the vertical-homology-to-Tor-resolution isomorphism is checked
against that pairing. The first coefficient module is proved nonflat from its two-torsion;
no flatness or output-isomorphism premise is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.CartanTensorCollapse

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private abbrev D : E := ModuleCat.of ℤ (ZMod 2)
private instance : Preadditive E := Abelian.toPreadditive
private instance : HasFiniteBiproducts E := CategoryTheory.Abelian.hasFiniteBiproducts
private instance : HasFiniteBiproducts (ChainComplex E ℕ) :=
  CategoryTheory.Abelian.hasFiniteBiproducts

private abbrev L : ChainComplex E ℕ :=
  ChainComplex.of (fun _ => N) (fun _ => 0) (by intro n; simp)

private theorem differential_zero (i j : ℕ) : L.d i j = 0 := by
  simp [L, ChainComplex.of.d]

private def coordinate : L.homology 0 ≅ N :=
  L.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (L.sc' 1 0 0)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)).left.homologyIso

private def P : CartanEilenbergResolution (C := E) L :=
  CartanEilenbergResolution.of (C := E) L

private def threeClass : L.homology 0 := coordinate.inv.hom 3
private abbrev K : ChainComplex E ℕ :=
  ChainComplex.of (fun _ => D) (fun _ => 0) (by intro n; simp)

private theorem k_d_zero (i j : ℕ) : K.d i j = 0 := by
  simp [K, ChainComplex.of.d]

private def kCoordinate : K.homology 0 ≅ D :=
  K.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (K.sc' 1 0 0)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)).left.homologyIso

private def oneClass : K.homology 0 := kCoordinate.inv.hom (1 : ZMod 2)

private def liftThree : (P.homologyResolution 0).complex.X 0 :=
  ((ModuleCat.epi_iff_surjective ((P.homologyResolution 0).π.f 0)).mp
    (by infer_instance) threeClass).choose

private theorem liftThree_spec : ((P.homologyResolution 0).π.f 0).hom liftThree = threeClass :=
  ((ModuleCat.epi_iff_surjective ((P.homologyResolution 0).π.f 0)).mp
    (by infer_instance) threeClass).choose_spec

private def rowClass : (P.cartanEilenbergVerticalHomologyResolution 0).complex.X 0 :=
  (P.cartanEilenbergVerticalHomologyZeroι.f 0).hom liftThree

private theorem row_value : coordinate.hom.hom
    (((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0).hom rowClass) = 3 := by
  have h := congrArg
    (fun f : (P.homologyResolution 0).complex ⟶ (ChainComplex.single₀ E).obj (L.homology 0) =>
      f.f 0) P.cartanEilenbergVerticalHomologyZeroι_comp_rowHomologyAugmentation
  have hv := ConcreteCategory.congr_hom h liftThree
  change ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0).hom rowClass =
    ((P.homologyResolution 0).π.f 0).hom liftThree at hv
  rw [hv, liftThree_spec, threeClass, ModuleCat.hom_inv_apply]

private abbrev pairZero : KunnethAntidiagonal 0 := ⟨(0, 0), by simp [KunnethAntidiagonal]⟩
private abbrev S := kunnethTorResolutionSummand (R := ℤ) K P pairZero
private abbrev family := fun ij : KunnethAntidiagonal 0 =>
  kunnethTorResolutionSummand (R := ℤ) K P ij

private def tensorTerm : S.X 0 := TensorProduct.tmul ℤ oneClass rowClass

private def detector : S.X 0 ⟶ D :=
  (kCoordinate.hom ⊗ₘ
    ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom)) ≫ (ρ_ D).hom

private theorem tensor_value : detector.hom tensorTerm = (1 : ZMod 2) := by
  change (ρ_ D).hom ((kCoordinate.hom ⊗ₘ
    ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom))
      (TensorProduct.tmul ℤ oneClass rowClass)) = (1 : ZMod 2)
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hr : ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom)
      rowClass = (3 : ℤ) := row_value
  rw [hr, oneClass, ModuleCat.hom_inv_apply]
  change (TensorProduct.rid ℤ (ZMod 2))
    (TensorProduct.tmul ℤ (1 : ZMod 2) (3 : ℤ)) = (1 : ZMod 2)
  rw [TensorProduct.rid_tmul, zsmul_eq_mul]
  change (3 : ZMod 2) = 1
  decide

private def sumTerm : (kunnethTorResolutionComplex (R := ℤ) K P 0).X 0 :=
  ((biproduct.ι family pairZero).f 0).hom tensorTerm

private def sumDetector : (kunnethTorResolutionComplex (R := ℤ) K P 0).X 0 ⟶ D :=
  (biproduct.π family pairZero).f 0 ≫ detector

private theorem sum_value : sumDetector.hom sumTerm = (1 : ZMod 2) := by
  have h : biproduct.ι family pairZero ≫ biproduct.π family pairZero = 𝟙 S :=
    biproduct.ι_π_self family pairZero
  have hf := congrArg (fun f : S ⟶ S => f.f 0) h
  have hv := ConcreteCategory.congr_hom hf tensorTerm
  change ((biproduct.π family pairZero).f 0).hom
    (((biproduct.ι family pairZero).f 0).hom tensorTerm) = tensorTerm at hv
  change detector.hom (((biproduct.π family pairZero).f 0).hom sumTerm) = (1 : ZMod 2)
  rw [sumTerm, hv]
  exact tensor_value

private abbrev pairing := kunnethCEVerticalHomologyPairing (R := ℤ) K P 0
private instance : IsIso pairing := isIso_kunnethCEVerticalHomologyPairing (R := ℤ) K P 0

private theorem sumTerm_ne_zero : sumTerm ≠ 0 := by
  intro hzero
  have h := congrArg sumDetector.hom hzero
  rw [sum_value, map_zero] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) h

example : sumDetector.hom sumTerm = (1 : ZMod 2) := sum_value

example : IsIso pairing := inferInstance

example : (pairing.f 0).hom sumTerm ≠ 0 := by
  intro hzero
  have h := congrArg (asIso (pairing.f 0)).inv.hom hzero
  change (asIso (pairing.f 0)).inv.hom
    ((asIso (pairing.f 0)).hom.hom sumTerm) = (asIso (pairing.f 0)).inv.hom 0 at h
  have hz := (asIso (pairing.f 0)).inv.hom.map_zero
  exact sumTerm_ne_zero ((ModuleCat.inv_hom_apply _ _).symm.trans (h.trans hz))

example :
    (kunnethCEVerticalHomologyComplexIso (R := ℤ) K P 0).inv = pairing :=
  kunnethCEVerticalHomologyComplexIso_inv (R := ℤ) K P 0

example : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hflat
  let _ : Module.Flat ℤ (ZMod 2) := hflat
  have hreg : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by decide)
  have hinj := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2) hreg
  have hzero : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_zero]
    change (2 : ZMod 2) = 0
    decide
  have h := hinj hzero
  exact (by decide : (1 : ZMod 2) ≠ 0) h

end MathlibExtTest.CartanTensorCollapse
