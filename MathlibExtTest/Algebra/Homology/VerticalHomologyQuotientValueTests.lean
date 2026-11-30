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
  simp only [L, downPair, ChainComplex.of_d, downDiff]

/-- The vertical column genuinely has nonzero differential; its value on one is two. -/
example : (L.d 1 0).hom (1 : ℤ) = 2 ∧ L.d 1 0 ≠ 0 := by
  have hv : (L.d 1 0).hom (1 : ℤ) = 2 := by
    rw [column_d]
    rfl
  refine ⟨hv, ?_⟩
  intro h
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at hv
  exact (by decide : (0 : ℤ) ≠ 2) hv

private lemma reduction_kills_two : ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0 := by
  have h := congrArg (fun f : column ⟶ quotientColumn => f.f 0) reduceColumn_kills_two
  change ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0 at h
  exact h

private def cycle : Z ⟶ L.cycles 0 :=
  L.liftCycles (i := 0) (𝟙 Z) 0 rfl (by
    rw [L.shape 0 0 (by simp)]
    exact CategoryTheory.Limits.comp_zero)

private lemma cycle_i : cycle ≫ L.iCycles 0 = 𝟙 Z :=
  L.liftCycles_i (i := 0) (𝟙 Z) 0 rfl (by
    rw [L.shape 0 0 (by simp)]
    exact CategoryTheory.Limits.comp_zero)

private def classMap : Z ⟶ L.homology 0 := cycle ≫ L.homologyπ 0
private def c₁ : L.homology 0 := classMap.hom (1 : ℤ)

private lemma boundary_cycle : L.toCycles 1 0 = ((2 : ℤ) • 𝟙 Z) ≫ cycle := by
  apply (cancel_mono (L.iCycles 0)).1
  rw [HomologicalComplex.toCycles_i, Category.assoc, cycle_i, Category.comp_id]
  exact column_d

private lemma class_two : (2 : ℤ) • c₁ = 0 := by
  have h : ((2 : ℤ) • 𝟙 Z) ≫ classMap = 0 := by
    have hb := L.toCycles_comp_homologyπ 1 0
    rw [boundary_cycle, Category.assoc] at hb
    exact hb
  have hm : (2 : ℤ) • classMap = 0 := by
    simpa only [Preadditive.zsmul_comp, Category.id_comp] using h
  have hv := ConcreteCategory.congr_hom hm (1 : ℤ)
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at hv
  exact hv

private lemma class_three : (3 : ℤ) • c₁ = c₁ := by
  rw [show (3 : ℤ) = 2 + 1 by rfl, add_smul, class_two, one_smul, zero_add]

private lemma boundary_reduction : (L.sc 0).toCycles ≫ (L.iCycles 0 ≫ reduce) = 0 := by
  change L.toCycles 1 0 ≫ (L.iCycles 0 ≫ reduce) = 0
  rw [← Category.assoc, HomologicalComplex.toCycles_i]
  rw [column_d]
  exact reduction_kills_two

private def decoder : L.homology 0 ⟶ Q :=
  (L.sc 0).descHomology (L.iCycles 0 ≫ reduce) boundary_reduction

private lemma decoder_π : L.homologyπ 0 ≫ decoder = L.iCycles 0 ≫ reduce :=
  (L.sc 0).π_descHomology (L.iCycles 0 ≫ reduce) boundary_reduction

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
  change (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) 0).map
      ((3 : ℤ) • 𝟙 L) = _
  rw [Functor.map_zsmul, Functor.map_id]

private lemma vertical_one : ((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁ = c₁ := by
  rw [vertical_map]
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact class_three

example : (2 : ℤ) • c₁ = 0 ∧ c₁ ≠ 0 := ⟨class_two, class_ne_zero⟩

example : decoder.hom c₁ = (1 : ZMod 2) := decoder_one

example : ((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁ = c₁ := vertical_one

example : decoder.hom (((B.verticalHomologyComplexOfShapes 0).d 1 0).hom c₁) =
    (1 : ZMod 2) := by
  rw [vertical_one, decoder_one]

example : (B.verticalHomologyComplexOfShapes 0).d 1 0 ≠ 0 := by
  intro h
  have hc := vertical_one
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
  exact class_ne_zero hc.symm

end VerticalHomologyQuotientValueTests
