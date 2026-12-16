/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.CategoryCohomology.RoosLimitZero
public import MathlibExt.CategoryTheory.CategoryCohomology.RoosCofreeContraction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic

/-!
# A nonzero integer Roos class and cofree vanishing

The constant integer diagram on the one-object discrete category has a limit cone whose
coefficient map is identity. Its actual Roos zero-cycle of value three maps to a homology
class still detected as three by the canonical limit comparison. The class is therefore
nonzero. The cofree diagram on the same nonzero coefficients has zero positive Roos homology
by its proved insertion contraction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CategoryCohomology

namespace MathlibExtTest.RoosIntegerLimitCofree

private abbrev I := Discrete Unit
private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev i : I := Discrete.mk ()
private abbrev M : I ⥤ C := (Functor.const I).obj N

private def coefficientCone : Cone M where
  pt := N
  π :=
    { app := fun _ => 𝟙 N
      naturality := by
        intro a b f
        change (𝟙 N) ≫ (𝟙 N) = (𝟙 N) ≫ (𝟙 N)
        rfl }

private def intoLimit : N ⟶ limit M := limit.lift M coefficientCone

private lemma intoLimit_π : intoLimit ≫ limit.π M i = 𝟙 N := limit.lift_π _ _

private def zeroCochain : N ⟶ (roosComplex M).X 0 := intoLimit ≫ roosLimitToZero M

private lemma zeroCochain_d : zeroCochain ≫ (roosComplex M).d 0 1 = 0 := by
  rw [zeroCochain, Category.assoc, roosLimitToZero_d_zero, comp_zero]

private def zeroCycle : N ⟶ (roosComplex M).cycles 0 :=
  (roosComplex M).liftCycles zeroCochain 1 ((ComplexShape.up ℕ).next_eq' rfl) zeroCochain_d

private lemma zeroCycle_i : zeroCycle ≫ (roosComplex M).iCycles 0 = zeroCochain :=
  (roosComplex M).liftCycles_i _ _ _ _

private def classMap : N ⟶ (roosComplex M).homology 0 :=
  zeroCycle ≫ (roosComplex M).homologyπ 0

private def detector : (roosComplex M).homology 0 ⟶ N :=
  (roosHomologyZeroIso M).hom ≫ limit.π M i

private lemma classMap_detector : classMap ≫ detector = 𝟙 N := by
  have hH : (roosComplex M).homologyπ 0 ≫ detector =
      (roosComplex M).iCycles 0 ≫ roosπ M (ComposableArrows.mk₀ (op i)) :=
    roosHomologyπ_zeroIso_hom_π M i
  have hπ : roosLimitToZero M ≫ roosπ M (ComposableArrows.mk₀ (op i)) =
      limit.π M i := roosLimitToZero_π M _
  calc
    classMap ≫ detector = zeroCycle ≫ ((roosComplex M).homologyπ 0 ≫ detector) :=
      Category.assoc _ _ _
    _ = zeroCycle ≫ ((roosComplex M).iCycles 0 ≫
        roosπ M (ComposableArrows.mk₀ (op i))) :=
      congrArg (fun f => zeroCycle ≫ f) hH
    _ = (zeroCycle ≫ (roosComplex M).iCycles 0) ≫
        roosπ M (ComposableArrows.mk₀ (op i)) := (Category.assoc _ _ _).symm
    _ = zeroCochain ≫ roosπ M (ComposableArrows.mk₀ (op i)) :=
      congrArg (fun f => f ≫ roosπ M (ComposableArrows.mk₀ (op i))) zeroCycle_i
    _ = intoLimit ≫ (roosLimitToZero M ≫ roosπ M (ComposableArrows.mk₀ (op i))) :=
      Category.assoc _ _ _
    _ = intoLimit ≫ limit.π M i := congrArg (fun f => intoLimit ≫ f) hπ
    _ = 𝟙 N := intoLimit_π

private def threeClass : (roosComplex M).homology 0 := classMap.hom 3

private lemma detected_three : detector.hom threeClass = (3 : ℤ) := by
  have h := congrArg (fun f : N ⟶ N => f.hom (3 : ℤ)) classMap_detector
  exact h

example : detector.hom threeClass = (3 : ℤ) := detected_three

example : threeClass ≠ 0 := by
  intro hzero
  have hz : detector.hom threeClass = 0 := (congrArg detector.hom hzero).trans detector.hom.map_zero
  have h : (3 : ℤ) = 0 := detected_three.symm.trans hz
  norm_num at h

example : ((roosCyclesLimitIso M).hom ≫ limit.π M i).hom (zeroCycle.hom 3) = (3 : ℤ) := by
  have h : zeroCycle ≫ (roosCyclesLimitIso M).hom ≫ limit.π M i = 𝟙 N := by
    let p : (roosComplex M).X 0 ⟶ N := roosπ M (ComposableArrows.mk₀ (op i))
    have hc : (roosCyclesLimitIso M).hom ≫ limit.π M i =
        (roosComplex M).iCycles 0 ≫ p := roosCyclesLimitIso_hom_π M i
    have hp : roosLimitToZero M ≫ p = limit.π M i := roosLimitToZero_π M _
    calc
      _ = zeroCycle ≫ ((roosComplex M).iCycles 0 ≫ p) :=
        congrArg (fun f => zeroCycle ≫ f) hc
      _ = (zeroCycle ≫ (roosComplex M).iCycles 0) ≫ p := (Category.assoc _ _ _).symm
      _ = zeroCochain ≫ p := congrArg (fun f => f ≫ p) zeroCycle_i
      _ = intoLimit ≫ (roosLimitToZero M ≫ p) := Category.assoc _ _ _
      _ = intoLimit ≫ limit.π M i := congrArg (fun f => intoLimit ≫ f) hp
      _ = 𝟙 N := intoLimit_π
  exact congrArg (fun f : N ⟶ N => f.hom (3 : ℤ)) h

private abbrev V : Discrete I ⥤ C := (Functor.const (Discrete I)).obj N
private abbrev RV : I ⥤ C := (discreteCofreeFunctor (I := I) C).obj V

example : IsZero ((roosComplex RV).homology 1) := isZero_roosCofree_homology_succ V 0

example : IsZero ((roosComplex RV).homology 2) := isZero_roosCofree_homology_succ V 1

end MathlibExtTest.RoosIntegerLimitCofree
