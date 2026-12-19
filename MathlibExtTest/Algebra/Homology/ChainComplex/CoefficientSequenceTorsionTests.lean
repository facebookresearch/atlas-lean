/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.CoefficientSequences
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Torsion in a specified split coefficient sequence

In each degree the sequence is Z → Z×Z → Z, using the first injection and second projection.
The middle differential is (a,b) ↦ (3b,0), so the sequence is split in each degree without
a chain-compatible right splitting. The native connecting map sends the unit class to 3
over Z and to zero over ZMod 3. The latter source class and its raw lift remain nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.CoefficientSequenceTorsion

private abbrev V := ModuleCat.of ℤ ℤ
private abbrev W := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev inl : V ⟶ W := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private abbrev inr : V ⟶ W := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
private abbrev fst : W ⟶ V := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private abbrev snd : W ⟶ V := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

private def Z : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => V) (fun _ => 0) (fun _ => by simp)

private theorem Z_d_zero (i j : ℕ) : Z.d i j = 0 := by
  simp [Z, ChainComplex.of.d]

private def offDiagonal : W ⟶ W := ModuleCat.ofHom
  { toFun p := (3 * p.2, 0)
    map_add' := by intro p q; ext <;> simp [mul_add]
    map_smul' := by intro r p; ext <;> simp [smul_eq_mul, mul_assoc, mul_left_comm] }

private def C : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => W) (fun _ => offDiagonal) (by
    intro n
    apply ModuleCat.hom_ext
    ext p
    simp [offDiagonal])

private def inclusion : Z ⟶ C :=
  ChainComplex.ofHom (fun _ => inl) (by
    intro n
    rw [Z_d_zero, ChainComplex.of_d]
    apply ModuleCat.hom_ext
    ext p
    simp [offDiagonal])

private def projection : C ⟶ Z :=
  ChainComplex.ofHom (fun _ => snd) (by
    intro n
    rw [Z_d_zero, ChainComplex.of_d]
    apply ModuleCat.hom_ext
    ext p
    simp [offDiagonal])

private def S : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk inclusion projection (by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext p
    rfl)

private def splitting (n : ℕ) :
    (S.map (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Splitting where
  r := fst
  s := inr
  f_r := by apply ModuleCat.hom_ext; ext p; rfl
  s_g := by apply ModuleCat.hom_ext; ext p; rfl
  id := by apply ModuleCat.hom_ext; ext p <;> simp

private abbrev F := ChainComplex.coefficientShortComplexFunctor ℤ S
private abbrev δ := ChainComplex.coefficientConnectingNatTrans ℤ S splitting 0
private abbrev T (M : ModuleCat ℤ) := F.obj M
private abbrev A (M : ModuleCat ℤ) :=
  (((ModuleCat.tensorBifunctorAt ℤ).obj M).mapHomologicalComplex (ComplexShape.down ℕ)).obj Z
private abbrev rid (M : ModuleCat ℤ) := TensorProduct.rid ℤ M
private abbrev ridMap (M : ModuleCat ℤ) := ModuleCat.ofHom (rid M).toLinearMap
private abbrev unitMap (M : ModuleCat ℤ) := ModuleCat.ofHom (rid M).symm.toLinearMap
private def rightLift (M : ModuleCat ℤ) : M ⟶ (T M).X₂.X 1 :=
  ModuleCat.ofHom ((TensorProduct.mk ℤ M (ℤ × ℤ)).flip (0, 1))

private theorem A_d_zero (M : ModuleCat ℤ) (i j : ℕ) : (A M).d i j = 0 := by
  change ((ModuleCat.tensorBifunctorAt ℤ).obj M).map (Z.d i j) = 0
  rw [Z_d_zero, Functor.map_zero]

private instance (M : ModuleCat ℤ) (n : ℕ) : IsIso ((A M).iCycles n) :=
  (A M).isIso_iCycles n ((ComplexShape.down ℕ).next n) rfl (A_d_zero M n _)

private instance (M : ModuleCat ℤ) (n : ℕ) : IsIso ((A M).homologyπ n) :=
  (A M).isIso_homologyπ ((ComplexShape.down ℕ).prev n) n rfl (A_d_zero M _ n)

private def unitCycles (M : ModuleCat ℤ) (n : ℕ) : M ⟶ (A M).cycles n :=
  unitMap M ≫ (asIso ((A M).iCycles n)).inv

private def unitClass (M : ModuleCat ℤ) (n : ℕ) : M ⟶ (A M).homology n :=
  unitCycles M n ≫ (A M).homologyπ n

private def readClass (M : ModuleCat ℤ) (n : ℕ) : (A M).homology n ⟶ M :=
  (asIso ((A M).homologyπ n)).inv ≫ (asIso ((A M).iCycles n)).hom ≫ ridMap M

private theorem unitCycles_i (M : ModuleCat ℤ) (n : ℕ) :
    unitCycles M n ≫ (A M).iCycles n = unitMap M := by
  simp only [unitCycles, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem unitClass_readClass (M : ModuleCat ℤ) (n : ℕ) :
    unitClass M n ≫ readClass M n = 𝟙 M := by
  simp only [unitClass, unitCycles, readClass, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  ext m
  exact (rid M).apply_symm_apply m

private theorem rightLift_projection (M : ModuleCat ℤ) :
    rightLift M ≫ (T M).g.f 1 = unitMap M := by
  apply ModuleCat.hom_ext
  ext m
  change TensorProduct.map (LinearMap.id : M →ₗ[ℤ] M) (LinearMap.snd ℤ ℤ ℤ)
      (m ⊗ₜ[ℤ] (0, 1)) = (rid M).symm m
  simp

private theorem rightLift_d (M : ModuleCat ℤ) :
    rightLift M ≫ (T M).X₂.d 1 0 = ((3 : ℤ) • 𝟙 M) ≫ unitMap M ≫ (T M).f.f 0 := by
  apply ModuleCat.hom_ext
  ext m
  change TensorProduct.map (LinearMap.id : M →ₗ[ℤ] M) offDiagonal.hom
      (m ⊗ₜ[ℤ] (0, 1)) =
    TensorProduct.map (LinearMap.id : M →ₗ[ℤ] M) (LinearMap.inl ℤ ℤ ℤ)
      ((rid M).symm ((3 : ℤ) • m))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  have hp : (3 : ℤ) • ((1 : ℤ), (0 : ℤ)) = (3, 0) := by ext <;> norm_num
  change m ⊗ₜ[ℤ] (3, 0) = ((3 : ℤ) • m) ⊗ₜ[ℤ] (1, 0)
  rw [← hp]
  exact (TensorProduct.smul_tmul (3 : ℤ) m ((1 : ℤ), (0 : ℤ))).symm

private theorem delta_unitClass (M : ModuleCat ℤ) :
    unitClass M 1 ≫ δ.app M = ((3 : ℤ) • 𝟙 M) ≫ unitClass M 0 := by
  let hT := ChainComplex.coefficientShortComplexFunctor_shortExact ℤ S splitting M
  let y₃ : M ⟶ (T M).X₃.homology 1 := unitClass M 1
  let y₂ : M ⟶ (T M).X₂.opcycles 1 := rightLift M ≫ (T M).X₂.pOpcycles 1
  let x₁ : M ⟶ (T M).X₁.cycles 0 := ((3 : ℤ) • 𝟙 M) ≫ unitCycles M 0
  have h₂ : y₂ ≫ HomologicalComplex.opcyclesMap (T M).g 1 =
      y₃ ≫ (T M).X₃.homologyι 1 := by
    dsimp only [y₂, y₃, unitClass]
    rw [Category.assoc, HomologicalComplex.p_opcyclesMap,
      ← Category.assoc, rightLift_projection]
    rw [Category.assoc, HomologicalComplex.homology_π_ι, ← Category.assoc, unitCycles_i]
  have h₁ : x₁ ≫ HomologicalComplex.cyclesMap (T M).f 0 =
      y₂ ≫ (T M).X₂.opcyclesToCycles 1 0 := by
    apply (cancel_mono ((T M).X₂.iCycles 0)).1
    dsimp only [x₁, y₂]
    rw [Category.assoc, HomologicalComplex.cyclesMap_i]
    simp only [Category.assoc]
    rw [reassoc_of% (unitCycles_i M 0)]
    rw [HomologicalComplex.opcyclesToCycles_iCycles, HomologicalComplex.p_fromOpcycles]
    exact (rightLift_d M).symm
  have hδ := hT.δ_eq' 1 0 (by rfl) y₃ y₂ x₁ h₂ h₁
  change unitClass M 1 ≫ hT.δ 1 0 (by rfl) = ((3 : ℤ) • 𝟙 M) ≫ unitClass M 0
  simpa only [x₁, y₃, unitClass, Category.assoc] using hδ

private theorem delta_unitClass_read (M : ModuleCat ℤ) :
    unitClass M 1 ≫ δ.app M ≫ readClass M 0 = (3 : ℤ) • 𝟙 M := by
  rw [← Category.assoc, delta_unitClass, Category.assoc, unitClass_readClass, Category.comp_id]

private abbrev M₃ := ModuleCat.of ℤ (ZMod 3)

example : Function.Injective (((3 : ℤ) • 𝟙 V).hom) := by
  intro a b h
  change (3 : ℤ) • a = 3 • b at h
  simp only [zsmul_eq_mul] at h
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h

example : (rid M₃) ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) = 1 := by simp

example : (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := by
  intro h
  have hv := congrArg (rid M₃) h
  simp at hv

example : (rid M₃) (TensorProduct.map (LinearMap.id : ZMod 3 →ₗ[ℤ] ZMod 3)
    (((3 : ℤ) • 𝟙 V).hom) ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))) = 0 := by
  rw [TensorProduct.map_tmul]
  change (rid M₃) ((1 : ZMod 3) ⊗ₜ[ℤ] (3 : ℤ)) = 0
  norm_num

example : (T M₃).ShortExact :=
  ChainComplex.coefficientShortComplexFunctor_shortExact ℤ S splitting M₃

example : (unitClass M₃ 1).hom (1 : ZMod 3) ≠ 0 := by
  intro h
  have hv := congrArg (readClass M₃ 1).hom h
  change (unitClass M₃ 1 ≫ readClass M₃ 1).hom (1 : ZMod 3) = _ at hv
  rw [unitClass_readClass, map_zero] at hv
  norm_num at hv

example : (readClass V 0).hom ((δ.app V).hom ((unitClass V 1).hom (1 : ℤ))) = 3 := by
  change (unitClass V 1 ≫ δ.app V ≫ readClass V 0).hom (1 : ℤ) = 3
  rw [delta_unitClass_read]
  norm_num

example : (readClass M₃ 0).hom ((δ.app M₃).hom ((unitClass M₃ 1).hom (1 : ZMod 3))) = 0 := by
  change (unitClass M₃ 1 ≫ δ.app M₃ ≫ readClass M₃ 0).hom (1 : ZMod 3) = 0
  rw [delta_unitClass_read]
  norm_num

example : (δ.app M₃).hom ((unitClass M₃ 1).hom (1 : ZMod 3)) = 0 := by
  have hδ : unitClass M₃ 1 ≫ δ.app M₃ = 0 := by
    rw [delta_unitClass]
    apply ModuleCat.hom_ext
    ext m
    simp
  change (unitClass M₃ 1 ≫ δ.app M₃).hom (1 : ZMod 3) = 0
  rw [hδ]
  rfl

example : ((T M₃).X₂.d 1 0).hom ((rightLift M₃).hom (1 : ZMod 3)) = 0 := by
  change (rightLift M₃ ≫ (T M₃).X₂.d 1 0).hom (1 : ZMod 3) = 0
  rw [rightLift_d]
  change ((T M₃).f.f 0).hom ((rid M₃).symm ((3 : ℤ) • (1 : ZMod 3))) = 0
  norm_num

example : ((F.map ((2 : ℤ) • 𝟙 M₃)).τ₃.f 1).hom
    ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) = (2 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ) := by
  rw [ChainComplex.coefficientShortComplexFunctor_map_τ₃_f_tmul]
  norm_num

example : (δ.app M₃) ≫ HomologicalComplex.homologyMap (F.map ((2 : ℤ) • 𝟙 M₃)).τ₁ 0 =
    HomologicalComplex.homologyMap (F.map ((2 : ℤ) • 𝟙 M₃)).τ₃ 1 ≫ δ.app M₃ :=
  ChainComplex.coefficientConnectingNatTrans_naturality ℤ S splitting 0 _

private def doubleFamily : S ⟶ S where
  τ₁ := (2 : ℤ) • 𝟙 Z
  τ₂ := (2 : ℤ) • 𝟙 C
  τ₃ := (2 : ℤ) • 𝟙 Z
  comm₁₂ := by simp [CategoryTheory.Preadditive.comp_zsmul, CategoryTheory.Preadditive.zsmul_comp]
  comm₂₃ := by simp [CategoryTheory.Preadditive.comp_zsmul, CategoryTheory.Preadditive.zsmul_comp]

example : (rid M₃) ((((ChainComplex.coefficientShortComplexNatTrans ℤ S doubleFamily).app M₃).τ₃.f 1).hom
    ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ))) = 2 := by
  rw [ChainComplex.coefficientShortComplexNatTrans_app_τ₃_f_tmul]
  change (rid M₃) ((1 : ZMod 3) ⊗ₜ[ℤ] (2 : ℤ)) = 2
  norm_num

example : δ.app V ≫ HomologicalComplex.homologyMap
    ((ChainComplex.coefficientShortComplexNatTrans ℤ S doubleFamily).app V).τ₁ 0 =
    HomologicalComplex.homologyMap
      ((ChainComplex.coefficientShortComplexNatTrans ℤ S doubleFamily).app V).τ₃ 1 ≫ δ.app V :=
  ChainComplex.coefficientConnectingNatTrans_naturality_shortComplex ℤ S splitting splitting doubleFamily V 0

end MathlibExtTest.CoefficientSequenceTorsion
