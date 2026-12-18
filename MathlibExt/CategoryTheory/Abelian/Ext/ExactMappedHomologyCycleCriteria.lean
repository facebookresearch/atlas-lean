/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyLinearClasses

/-!
# Actual exact-functor homology obstructions in original cycle-boundary coordinates

The actual exact homology map kills an original class precisely when its exact
cycle image is an actual target boundary. Original source cycle representatives
therefore characterize its full kernel, zero, injectivity and surjectivity across
independent Ext worlds. None of these conditions is assumed to construct the map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual exact homology map kills a class exactly when its cycle image is a
target boundary.**
For original `F,S,r,m` and `z∈Z_C^m(S)`,
\(F_H([z])=0\iff F_Z(z)\in B_D^m(FS)\).

Source: earned exact homology class formula and actual native target boundary-zero criterion.
-/
theorem exactCoefficientHomologyLinearMap_class_zero_iff (z : coefficientCycles r S m) :
    exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom z) = 0 ↔
      exactCoefficientCycleLinearMap F r S m z ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  rw [exactCoefficientHomologyLinearMap_class]
  exact coefficientCycleClass_zero_iff (r.map F) (S.map (exactCoefficientFunctor F)) m _

/-- **Every actual exact-homology kernel vector has an original cycle-boundary representative.**
For original `F,S,r,m` and source homology vector `h`, `F_H(h)=0` iff some original
cycle represents `h` and its actual exact cycle image belongs to the target boundary module.

Source: earned original source cycle-class surjectivity and exact class-zero criterion.
-/
theorem exactCoefficientHomologyLinearMap_kernel_iff
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m h = 0 ↔
      ∃ z : coefficientCycles r S m, (coefficientCycleClass r S m).hom z = h ∧
        exactCoefficientCycleLinearMap F r S m z ∈
          coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  constructor
  · intro hh
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, hz, (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mp ?_⟩
    rwa [hz]
  · rintro ⟨z, hz, hb⟩
    rw [← hz]
    exact (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mpr hb

/-- **The actual exact homology map is zero exactly when all original cycle images are boundaries.**
For original `F,S,r,m`, \(F_H=0\iff F_Z(Z_C^m(S))\subseteq B_D^m(FS)\), with the
actual exact cycle map and original target boundary range.

Source: actual exact class-zero criterion and original source cycle representatives.
-/
theorem exactCoefficientHomologyLinearMap_zero_iff :
    exactCoefficientHomologyLinearMap F r S m = 0 ↔
      ∀ z : coefficientCycles r S m, exactCoefficientCycleLinearMap F r S m z ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  constructor
  · intro h z
    apply (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mp
    rw [h] <;> rfl
  · intro hz
    apply LinearMap.ext
    intro h
    obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
    exact (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mpr (hz z)

/-- **Actual exact homology injectivity is original cycle-boundary reflection.**
For original `F,S,r,m`, `F_H` is injective iff every original cycle whose exact
image is an actual target boundary already belongs to the original source boundary range.

Source: native linear difference-kernel criterion and earned actual cycle-class formula.
-/
theorem exactCoefficientHomologyLinearMap_injective_iff :
    Function.Injective (exactCoefficientHomologyLinearMap F r S m) ↔
      ∀ z : coefficientCycles r S m, exactCoefficientCycleLinearMap F r S m z ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m →
          z ∈ coefficientBoundaries r S m := by
  constructor
  · intro hi z hz
    apply (coefficientCycleClass_zero_iff r S m z).mp
    apply hi
    rw [map_zero]
    exact (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mpr hz
  · intro href h h' hh'
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m (h - h')
    have hk : exactCoefficientHomologyLinearMap F r S m
        ((coefficientCycleClass r S m).hom z) = 0 := by
      rw [hz, map_sub, hh', sub_self]
    have hb := href z ((exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mp hk)
    have hc := (coefficientCycleClass_zero_iff r S m z).mpr hb
    rw [hz] at hc
    exact sub_eq_zero.mp hc

/-- **Actual exact homology surjectivity is original exact cycle lifting modulo target boundaries.**
For original `F,S,r,m`, every target cycle must differ from an actual exact source
cycle image by an original target boundary. No target homology surjectivity is a premise.

Source: earned original source/target cycle representatives and actual class differences.
-/
theorem exactCoefficientHomologyLinearMap_surjective_iff :
    Function.Surjective (exactCoefficientHomologyLinearMap F r S m) ↔
      ∀ z' : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
        ∃ z : coefficientCycles r S m, z' - exactCoefficientCycleLinearMap F r S m z ∈
          coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  constructor
  · intro hs z'
    obtain ⟨h, hh⟩ := hs
      ((coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom z')
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, (coefficientCycleClass_eq_iff (r.map F)
      (S.map (exactCoefficientFunctor F)) m z' _).mp ?_⟩
    exact hh.symm.trans ((congrArg (exactCoefficientHomologyLinearMap F r S m) hz).symm.trans
      (exactCoefficientHomologyLinearMap_class F r S m z))
  · intro hlift h'
    obtain ⟨z', hz'⟩ := coefficientCycleClass_surjective (r.map F)
      (S.map (exactCoefficientFunctor F)) m h'
    obtain ⟨z, hz⟩ := hlift z'
    refine ⟨(coefficientCycleClass r S m).hom z, ?_⟩
    exact (exactCoefficientHomologyLinearMap_class F r S m z).trans
      (((coefficientCycleClass_eq_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z' _).mpr
        hz).symm.trans hz')

/-- **An actual original cycle killed modulo target boundaries obstructs exact homology
injectivity.**
For original `F,S,r,m` and a cycle `z∉B_C^m(S)` whose exact image lies in `B_D^m(FS)`,
the actual native exact homology map is not injective.

Source: earned original cycle-boundary reflection criterion.
-/
theorem exactCoefficientHomologyLinearMap_not_injective
    (z : coefficientCycles r S m) (hz : z ∉ coefficientBoundaries r S m)
    (hFz : exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    ¬ Function.Injective (exactCoefficientHomologyLinearMap F r S m) := by
  intro hi
  exact hz ((exactCoefficientHomologyLinearMap_injective_iff F r S m).mp hi z hFz)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
