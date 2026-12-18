/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleCriteria

/-!
# Joint actual exact homology detection by original cycle images

Two actual raw exact homology comparisons give a native product linear map.
Its kernel is the intersection of the two actual kernels, and its original
cycle-class obstruction is simultaneous target-boundary membership. Its raw
comparison prerequisite is the source-reviewed actual public library on #58927;
the present joint continuation remains private and pending independent source review.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Two actual exact homology maps give their native joint product comparison.**
For original `F:C→D`, `G:C→E`, `S,r,m`, the map sends a native source vector `h`
to its two actual raw exact images, with independent target Ext worlds.

Source: earned original raw exact homology linear maps and native linear-map product.
-/
def jointExactHomologyLinearMap :
    (coefficientHomologyFunctor r m).obj S →ₗ[A]
      ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
        (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :=
  (exactCoefficientHomologyLinearMap F r S m).prod
    (exactCoefficientHomologyLinearMap G r S m)

/-- **The actual joint exact homology map has exactly the two simultaneous kernel conditions.**
For original `F,G,S,r,m,h`, the joint image is zero iff both actual original exact
homology images are zero, with no detection outcome assumed.

Source: native product linear-map value and actual zero product coordinates.
-/
theorem jointExactHomologyLinearMap_zero_iff
    (h : (coefficientHomologyFunctor r m).obj S) :
    jointExactHomologyLinearMap F G r S m h = 0 ↔
      exactCoefficientHomologyLinearMap F r S m h = 0 ∧
        exactCoefficientHomologyLinearMap G r S m h = 0 := by
  constructor
  · intro hh
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  · rintro ⟨hf, hg⟩
    exact Prod.ext hf hg

/-- **The actual joint exact homology kernel is the intersection of the original two kernels.**
For original `F,G,S,r,m`, the native submodule identity is
\(\ker(F_H,G_H)=\ker F_H\cap\ker G_H\).

Source: the proved actual joint zero-vector criterion and native kernel membership.
-/
theorem jointExactHomologyLinearMap_kernel :
    (jointExactHomologyLinearMap F G r S m).ker =
      (exactCoefficientHomologyLinearMap F r S m).ker ⊓
        (exactCoefficientHomologyLinearMap G r S m).ker := by
  apply Submodule.ext
  exact jointExactHomologyLinearMap_zero_iff F G r S m

/-- **An original cycle is killed by both comparisons precisely when both
images are target boundaries.**
For original `F,G,S,r,m,z`, the native joint class image is zero iff `F_Z(z)` and
`G_Z(z)` belong to their actual original target boundary modules.

Source: earned individual exact class-zero criteria and actual native product zero conditions.
-/
theorem jointExactHomologyLinearMap_class_zero_iff (z : coefficientCycles r S m) :
    jointExactHomologyLinearMap F G r S m ((coefficientCycleClass r S m).hom z) = 0 ↔
      exactCoefficientCycleLinearMap F r S m z ∈
          coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
        exactCoefficientCycleLinearMap G r S m z ∈
          coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  rw [jointExactHomologyLinearMap_zero_iff]
  exact and_congr (exactCoefficientHomologyLinearMap_class_zero_iff F r S m z)
    (exactCoefficientHomologyLinearMap_class_zero_iff G r S m z)

/-- **Actual joint homology injectivity is simultaneous original cycle-boundary reflection.**
For original `F,G,S,r,m`, the joint comparison is injective iff any original cycle
whose two exact images are actual target boundaries already belongs to the original source boundary.

Source: native product linearity and earned original source cycle representatives.
-/
theorem jointExactHomologyLinearMap_injective_iff :
    Function.Injective (jointExactHomologyLinearMap F G r S m) ↔
      ∀ z : coefficientCycles r S m,
        (exactCoefficientCycleLinearMap F r S m z ∈
            coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
          exactCoefficientCycleLinearMap G r S m z ∈
            coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m) →
        z ∈ coefficientBoundaries r S m := by
  constructor
  · intro hi z hz
    apply (coefficientCycleClass_zero_iff r S m z).mp
    apply hi
    rw [map_zero]
    exact (jointExactHomologyLinearMap_class_zero_iff F G r S m z).mpr hz
  · intro href h h' hh'
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m (h - h')
    have hk : jointExactHomologyLinearMap F G r S m
        ((coefficientCycleClass r S m).hom z) = 0 := by
      rw [hz, map_sub, hh', sub_self]
    have hb := href z ((jointExactHomologyLinearMap_class_zero_iff F G r S m z).mp hk)
    have hc := (coefficientCycleClass_zero_iff r S m z).mpr hb
    rw [hz] at hc
    exact sub_eq_zero.mp hc

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
