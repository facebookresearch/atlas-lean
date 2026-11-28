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

public import MathlibExt.Algebra.Homology.CartanEilenberg.TensorTorResolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.Existence
public import MathlibExt.Algebra.Category.ModuleCat.TorFlat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonzero tensor-resolution terms and flat-left Tor vanishing

The zero-differential integer complex supplies its degree-zero homology coordinate. An actual
Cartan–Eilenberg resolution supplies a lift of three through its proven augmentation. The
finite antidiagonal tensor resolution contains the tensor of two with this lift; its
coefficient detector has value six, before and after the finite-summand injection.

Positive Tor vanishes with first factor the regular integer module and second factor `ZMod 2`.
The second module has the nonzero element one killed by two; no flatness condition on that
second factor is supplied. The resolution-homology comparison is also checked on its actual
antidiagonal summand.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.CartanTensorTor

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
private def twoClass : L.homology 0 := coordinate.inv.hom 2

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
private abbrev S := kunnethTorResolutionSummand (R := ℤ) L P pairZero
private abbrev family := fun ij : KunnethAntidiagonal 0 =>
  kunnethTorResolutionSummand (R := ℤ) L P ij

private def tensorTerm : S.X 0 := TensorProduct.tmul ℤ twoClass rowClass

private def detector : S.X 0 ⟶ N :=
  (coordinate.hom ⊗ₘ
    ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom)) ≫ (λ_ N).hom

private theorem tensor_value : detector.hom tensorTerm = 6 := by
  change (λ_ N).hom ((coordinate.hom ⊗ₘ
    ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom))
      (TensorProduct.tmul ℤ twoClass rowClass)) = 6
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hr : ((P.cartanEilenbergVerticalHomologyResolution 0).π.f 0 ≫ coordinate.hom)
      rowClass = (3 : ℤ) := row_value
  rw [hr, twoClass, ModuleCat.hom_inv_apply]
  change (TensorProduct.lid ℤ ℤ) (TensorProduct.tmul ℤ (2 : ℤ) (3 : ℤ)) = 6
  rw [TensorProduct.lid_tmul]
  norm_num [smul_eq_mul]

private def sumTerm : (kunnethTorResolutionComplex (R := ℤ) L P 0).X 0 :=
  ((biproduct.ι family pairZero).f 0).hom tensorTerm

private def sumDetector : (kunnethTorResolutionComplex (R := ℤ) L P 0).X 0 ⟶ N :=
  (biproduct.π family pairZero).f 0 ≫ detector

private theorem sum_value : sumDetector.hom sumTerm = 6 := by
  have h : biproduct.ι family pairZero ≫ biproduct.π family pairZero = 𝟙 S :=
    biproduct.ι_π_self family pairZero
  have hf := congrArg (fun f : S ⟶ S => f.f 0) h
  have hv := ConcreteCategory.congr_hom hf tensorTerm
  change ((biproduct.π family pairZero).f 0).hom
    (((biproduct.ι family pairZero).f 0).hom tensorTerm) = tensorTerm at hv
  change detector.hom (((biproduct.π family pairZero).f 0).hom sumTerm) = 6
  rw [sumTerm, hv]
  exact tensor_value

example : detector.hom tensorTerm = 6 := tensor_value

example : sumDetector.hom sumTerm = 6 := sum_value

example : sumTerm ≠ 0 := by
  intro hzero
  have h := congrArg sumDetector.hom hzero
  rw [sum_value, map_zero] at h
  norm_num at h

example : IsZero (((CategoryTheory.Tor E 1).obj N).obj D) :=
  CategoryTheory.isZero_Tor_succ_of_flat_left N D 0

example : IsZero (((CategoryTheory.Tor E 2).obj N).obj D) :=
  CategoryTheory.isZero_Tor_succ_of_flat_left N D 1

example : (2 : ℤ) • (1 : ZMod 2) = 0 := by
  rw [zsmul_eq_mul, mul_one]
  change (2 : ZMod 2) = 0
  decide

example : (1 : ZMod 2) ≠ 0 := by decide

example :
    homologyMap (biproduct.ι family pairZero) 0 ≫
        (kunnethTorResolutionHomologyIso (R := ℤ) L P 0 0).hom =
      ((P.cartanEilenbergVerticalHomologyResolution 0).isoLeftDerivedObj
        ((tensoringLeft E).obj (L.homology 0)) 0).inv ≫
      biproduct.ι (fun ij : KunnethAntidiagonal 0 =>
        ((CategoryTheory.Tor E 0).obj (L.homology ij.val.1)).obj (L.homology ij.val.2)) pairZero :=
  kunnethTorResolutionHomologyIso_ι (R := ℤ) L P 0 0 pairZero

end MathlibExtTest.CartanTensorTor
