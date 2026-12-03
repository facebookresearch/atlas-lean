/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.VerticalHomologyComplex
import MathlibExtTest.Algebra.Homology.SignedTotalizationFixture
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Tactic.NormNum

/-!
# The nonzero vertical quotient class under multiplication by three

Both vertical columns are the actual integral complex Z --2→ Z. The horizontal chain map
is multiplication by three in both degrees. A degree-zero cycle with value one gives a
homology class; its order-two boundary relation is proved from the original differential.
Reduction modulo two descends through the actual homology cokernel and detects that the
class is nonzero. The public vertical-homology differential fixes this class and its detector.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

namespace VerticalHomologyQuotientValueTests

private abbrev L : ChainComplex C ℕ := downPair ((2 : ℤ) • 𝟙 Z)
private abbrev triple : L ⟶ L := (3 : ℤ) • 𝟙 L
private abbrev B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  downPair triple

private lemma column_d : L.d 1 0 = (2 : ℤ) • 𝟙 Z := by
  exact ChainComplex.of_d (pairObjects Z) (downDiff ((2 : ℤ) • 𝟙 Z)) 0

/-- The vertical column genuinely has nonzero differential; its value on one is two. -/
example : (L.d 1 0).hom (1 : ℤ) = 2 ∧ L.d 1 0 ≠ 0 := by
  have hv : (L.d 1 0).hom (1 : ℤ) = 2 := by
    rw [column_d]
    norm_num [ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply]
  refine ⟨hv, ?_⟩
  intro h
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at hv
  exact (by decide : (0 : ℤ) ≠ 2) hv

private lemma reduction_kills_two : ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0 := by
  have h := congrArg (fun f : column ⟶ quotientColumn => f.f 0) reduceColumn_kills_two
  change ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0 at h
  exact h

private lemma next_zero : (ComplexShape.down ℕ).next 0 = 0 :=
  (ComplexShape.down ℕ).next_eq_self' 0 (fun k => Nat.succ_ne_zero k)

private lemma column_d_zero : L.d 0 0 = 0 := L.shape 0 0 (by simp)

private def cycle : Z ⟶ L.cycles 0 :=
  L.liftCycles (i := 0) (𝟙 Z) 0 next_zero (by
    rw [column_d_zero]
    exact CategoryTheory.Limits.comp_zero)

private lemma cycle_i : cycle ≫ L.iCycles 0 = 𝟙 Z :=
  L.liftCycles_i (i := 0) (𝟙 Z) 0 next_zero (by
    rw [column_d_zero]
    exact CategoryTheory.Limits.comp_zero)

private def classMap : Z ⟶ L.homology 0 := cycle ≫ L.homologyπ 0
private def c₁ : L.homology 0 := classMap.hom (1 : ℤ)

private lemma boundary_cycle : L.toCycles 1 0 = ((2 : ℤ) • 𝟙 Z) ≫ cycle := by
  apply (cancel_mono (L.iCycles 0)).1
  calc
    L.toCycles 1 0 ≫ L.iCycles 0 = L.d 1 0 := L.toCycles_i 1 0
    _ = (2 : ℤ) • 𝟙 Z := column_d
    _ = ((2 : ℤ) • 𝟙 Z) ≫ cycle ≫ L.iCycles 0 :=
      ((congrArg (fun f : Z ⟶ Z => ((2 : ℤ) • 𝟙 Z) ≫ f) cycle_i).trans
        (Category.comp_id _)).symm
    _ = (((2 : ℤ) • 𝟙 Z) ≫ cycle) ≫ L.iCycles 0 := (Category.assoc _ _ _).symm

private lemma class_two : (2 : ℤ) • c₁ = 0 := by
  have hb : (((2 : ℤ) • 𝟙 Z) ≫ cycle) ≫ L.homologyπ 0 = 0 :=
    (congrArg (fun f : Z ⟶ L.cycles 0 => f ≫ L.homologyπ 0)
      boundary_cycle.symm).trans (L.toCycles_comp_homologyπ 1 0)
  have h : ((2 : ℤ) • 𝟙 Z) ≫ classMap = 0 :=
    (Category.assoc ((2 : ℤ) • 𝟙 Z) cycle (L.homologyπ 0)).symm.trans hb
  have hm : (2 : ℤ) • classMap = 0 := by
    simpa only [Preadditive.zsmul_comp, Category.id_comp] using h
  have hv := congrArg (fun f : Z ⟶ L.homology 0 => f.hom (1 : ℤ)) hm
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at hv
  exact hv

private lemma class_three : (3 : ℤ) • c₁ = c₁ := by
  calc
    (3 : ℤ) • c₁ = (2 : ℤ) • c₁ + (1 : ℤ) • c₁ := add_zsmul c₁ (2 : ℤ) (1 : ℤ)
    _ = c₁ := by rw [class_two, one_zsmul, zero_add]

private lemma boundary_reduction : L.toCycles 1 0 ≫ (L.iCycles 0 ≫ reduce) = 0 := by
  calc
    L.toCycles 1 0 ≫ (L.iCycles 0 ≫ reduce) = L.d 1 0 ≫ reduce :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f : Z ⟶ Z => f ≫ reduce) (L.toCycles_i 1 0))
    _ = ((2 : ℤ) • 𝟙 Z) ≫ reduce := congrArg (fun f : Z ⟶ Z => f ≫ reduce) column_d
    _ = 0 := reduction_kills_two

private def decoder : L.homology 0 ⟶ Q :=
  (L.homologyIsCokernel (i := 1) (j := 0)
    (by simpa only [Nat.zero_add] using (ChainComplex.prev ℕ 0))).desc
      (CokernelCofork.ofπ (L.iCycles 0 ≫ reduce) boundary_reduction)

private lemma decoder_π : L.homologyπ 0 ≫ decoder = L.iCycles 0 ≫ reduce :=
  Cofork.IsColimit.π_desc (L.homologyIsCokernel (i := 1) (j := 0)
    (by simpa only [Nat.zero_add] using (ChainComplex.prev ℕ 0)))

private lemma classMap_decoder : classMap ≫ decoder = reduce := by
  dsimp only [classMap]
  rw [Category.assoc, decoder_π, ← Category.assoc, cycle_i, Category.id_comp]

private lemma decoder_one : decoder.hom c₁ = (1 : ZMod 2) := by
  have h := ConcreteCategory.congr_hom classMap_decoder (1 : ℤ)
  simp only [ConcreteCategory.comp_apply] at h
  change decoder.hom c₁ = reduce.hom (1 : ℤ) at h
  exact h.trans (by simp [reduce])

private lemma class_ne_zero : c₁ ≠ 0 := by
  intro h
  have hc := decoder_one
  rw [h, map_zero] at hc
  exact (by decide : (0 : ZMod 2) ≠ 1) hc

private lemma vertical_map : (B.verticalHomologyComplexOfShapes 0).d 1 0 =
    (3 : ℤ) • 𝟙 (L.homology 0) := by
  change HomologicalComplex.homologyMap triple 0 = _
  have hm : HomologicalComplex.homologyMap ((3 : ℤ) • 𝟙 L) 0 =
      (3 : ℤ) • HomologicalComplex.homologyMap (𝟙 L) 0 :=
    CategoryTheory.Functor.map_zsmul
      (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) 0)
        (f := 𝟙 L) (r := (3 : ℤ))
  exact hm.trans (congrArg (fun f : L.homology 0 ⟶ L.homology 0 => (3 : ℤ) • f)
    (HomologicalComplex.homologyMap_id (K := L) (i := 0)))

private lemma vertical_one : ((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁ = c₁ := by
  have hm : ((B.verticalHomologyComplexOfShapes 0).d 1 0 :
      L.homology 0 ⟶ L.homology 0) = (3 : ℤ) • 𝟙 (L.homology 0) := vertical_map
  have hv := congrArg (fun f : L.homology 0 ⟶ L.homology 0 => f.hom c₁) hm
  have h3 : (((3 : ℤ) • 𝟙 (L.homology 0) :
      L.homology 0 ⟶ L.homology 0).hom c₁) = c₁ := by
    have he := (LinearMap.applyₗ (R := ℤ) c₁).map_zsmul
      (LinearMap.id : L.homology 0 →ₗ[ℤ] L.homology 0) (3 : ℤ)
    simpa only [ModuleCat.hom_zsmul, ModuleCat.hom_id,
      LinearMap.applyₗ_apply_apply, LinearMap.id_apply] using he.trans class_three
  exact hv.trans h3

example : (2 : ℤ) • c₁ = 0 ∧ c₁ ≠ 0 := ⟨class_two, class_ne_zero⟩

example : decoder.hom c₁ = (1 : ZMod 2) := decoder_one

example : ((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁ = c₁ := vertical_one

example : decoder.hom (((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁) =
    (1 : ZMod 2) := by
  rw [vertical_one, decoder_one]

example : (B.verticalHomologyComplexOfShapes 0).d 1 0 ≠ 0 := by
  intro h
  have hm : ((B.verticalHomologyComplexOfShapes 0).d 1 0 :
      L.homology 0 ⟶ L.homology 0) = (0 : L.homology 0 ⟶ L.homology 0) := h
  have hc := congrArg (fun f : L.homology 0 ⟶ L.homology 0 => f.hom c₁) hm
  have hz : (((B.verticalHomologyComplexOfShapes 0).d 1 0 :
      L.homology 0 ⟶ L.homology 0).hom c₁) = 0 := by
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hc
  have hv : (((B.verticalHomologyComplexOfShapes 0).d 1 0 :
      L.homology 0 ⟶ L.homology 0).hom c₁) = c₁ := vertical_one
  exact class_ne_zero (hv.symm.trans hz)

end VerticalHomologyQuotientValueTests
