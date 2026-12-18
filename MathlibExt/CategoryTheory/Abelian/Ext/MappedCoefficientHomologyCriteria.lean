/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps

/-!
# Original cycle-boundary criteria for arbitrary coefficient homology maps

An original coefficient complex morphism acts on native homology through its
actual cycle map. Its kernel, injectivity and surjectivity are characterized by
original cycle representatives and actual target boundary membership. No
homology map outcome, exactness of the coefficient functor or flatness is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **An actual homology map kills a cycle class precisely when its original image is a boundary.**
For ring `A`, original `b:S→T`, source `r`, degree `m`, and `z∈Z_r^m(S)`,
\(H(b)[z]=0\iff Z(b)(z)\in B_r^m(T)\).

Source: actual cycle-class naturality and the earned target boundary-zero criterion.
-/
theorem coefficientHomologyMap_class_zero_iff (z : coefficientCycles r S m) :
    ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom z) = 0 ↔
      (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m := by
  have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj T => f.hom z)
    (coefficientCycleClass_naturality r b m)
  change ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom z) =
    (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom z) at hn
  rw [hn]
  exact coefficientCycleClass_zero_iff r T m _

/-- **Every actual homology-map kernel vector has an original cycle-boundary representative.**
For original `b,r,m` and native source homology vector `h`, \(H(b)(h)=0\) iff some
actual `z∈Z_r^m(S)` represents `h` and its original cycle image belongs to `B_r^m(T)`.

Source: earned original cycle-class surjectivity and the actual class kernel criterion.
-/
theorem coefficientHomologyMap_kernel_iff
    (h : (coefficientHomologyFunctor r m).obj S) :
    ((coefficientHomologyFunctor r m).map b).hom h = 0 ↔
      ∃ z : coefficientCycles r S m, (coefficientCycleClass r S m).hom z = h ∧
        (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m := by
  constructor
  · intro hh
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, hz, (coefficientHomologyMap_class_zero_iff r b m z).mp ?_⟩
    rwa [hz]
  · rintro ⟨z, hz, hb⟩
    rw [← hz]
    exact (coefficientHomologyMap_class_zero_iff r b m z).mpr hb

/-- **The actual homology map is zero exactly when every original cycle image is a boundary.**
For original `b,r,m`, \(H(b)=0\iff Z(b)(Z_r^m(S))\subseteq B_r^m(T)\).

Source: actual cycle representatives of all source homology vectors and target boundary criteria.
-/
theorem coefficientHomologyMap_zero_iff :
    (coefficientHomologyFunctor r m).map b = 0 ↔
      ∀ z : coefficientCycles r S m,
        (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m := by
  constructor
  · intro h z
    apply (coefficientHomologyMap_class_zero_iff r b m z).mp
    rw [h] <;> rfl
  · intro hz
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
    exact (coefficientHomologyMap_class_zero_iff r b m z).mpr (hz z)

/-- **Actual homology injectivity is original target-boundary reflection on cycles.**
For original `b,r,m`, `H(b)` is injective iff every original cycle whose image lies
in the actual target boundary range already belongs to the actual source boundary range.

Source: actual class-kernel criterion, linearity, and original cycle representatives.
-/
theorem coefficientHomologyMap_injective_iff :
    Function.Injective ((coefficientHomologyFunctor r m).map b).hom ↔
      ∀ z : coefficientCycles r S m,
        (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m →
          z ∈ coefficientBoundaries r S m := by
  constructor
  · intro hi z hz
    apply (coefficientCycleClass_zero_iff r S m z).mp
    apply hi
    rw [map_zero]
    exact (coefficientHomologyMap_class_zero_iff r b m z).mpr hz
  · intro href h h' he
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m (h - h')
    have hk : ((coefficientHomologyFunctor r m).map b).hom
        ((coefficientCycleClass r S m).hom z) = 0 := by
      rw [hz, map_sub, he, sub_self]
    have hb := href z ((coefficientHomologyMap_class_zero_iff r b m z).mp hk)
    have hc := (coefficientCycleClass_zero_iff r S m z).mpr hb
    rw [hz] at hc
    exact sub_eq_zero.mp hc

/-- **Actual homology surjectivity is original cycle lifting modulo target boundaries.**
For original `b,r,m`, `H(b)` is surjective iff every actual target cycle `z'`
differs from some original source cycle image by an actual target boundary.

Source: original cycle-class representatives and the native class-difference criterion.
-/
theorem coefficientHomologyMap_surjective_iff :
    Function.Surjective ((coefficientHomologyFunctor r m).map b).hom ↔
      ∀ z' : coefficientCycles r T m, ∃ z : coefficientCycles r S m,
        z' - (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m := by
  constructor
  · intro hs z'
    obtain ⟨h, hh⟩ := hs ((coefficientCycleClass r T m).hom z')
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, (coefficientCycleClass_eq_iff r T m z' _).mp ?_⟩
    have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
      (coefficientHomologyFunctor r m).obj T => f.hom z)
      (coefficientCycleClass_naturality r b m)
    change ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom z) =
      (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom z) at hn
    exact hh.symm.trans ((congrArg ((coefficientHomologyFunctor r m).map b).hom hz).symm.trans hn)
  · intro hlift h'
    obtain ⟨z', hz'⟩ := coefficientCycleClass_surjective r T m h'
    obtain ⟨z, hz⟩ := hlift z'
    refine ⟨(coefficientCycleClass r S m).hom z, ?_⟩
    have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
      (coefficientHomologyFunctor r m).obj T => f.hom z)
      (coefficientCycleClass_naturality r b m)
    exact hn.trans (((coefficientCycleClass_eq_iff r T m z' _).mpr hz).symm.trans hz')

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
