/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyKernelImageCokernel

/-!
# Original identity and composition of actual raw exact homology maps

Original source cycle representatives determine every native homology vector.
The exact cycle identity/composition laws therefore give the actual raw homology
identity and composition across independent category and Ext worlds. These are
proved from native class values, not supplied as comparison laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Actual raw exact homology transport by the identity retains every original vector.**
For original `S,r,m` in one fixed Ext world, the actual identity comparison sends
every native homology vector to itself, by its original cycle representative.

Source: earned exact homology class formula and original exact coefficient identity.
-/
theorem exactCoefficientHomologyLinearMap_id
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap (𝟭 C) r S m h = h := by
  obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
  rw [exactCoefficientHomologyLinearMap_class]
  apply congrArg (coefficientCycleClass r S m).hom
  apply Subtype.ext
  exact exactCoefficientLinearMap_id r S.X₂ m z.val

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Composed exact functors retain the actual raw homology comparison across all
three Ext worlds.**
For original `F:C→D`, `G:D→E`, `S,r,m,h`, \((GF)_H(h)=G_H(F_H(h))\), using
the original exact coefficient complex and native cycle-image composition.

Source: earned raw homology class values and original exact cycle-map composition.
-/
theorem exactCoefficientHomologyLinearMap_comp
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap (F ⋙ G) r S m h =
      exactCoefficientHomologyLinearMap G (r.map F) (S.map (exactCoefficientFunctor F)) m
        (exactCoefficientHomologyLinearMap F r S m h) := by
  obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
  rw [exactCoefficientHomologyLinearMap_class, exactCoefficientHomologyLinearMap_class,
    exactCoefficientHomologyLinearMap_class]
  apply congrArg (coefficientCycleClass (r.map (F ⋙ G))
    (S.map (exactCoefficientFunctor (F ⋙ G))) m).hom
  exact exactCoefficientCycleLinearMap_comp (F := F) (r := r) (G := G) S m z

/-- **The actual raw homology comparison composes as native linear maps.**
For original `F,G,S,r,m`, the exact comparison of `F⋙G` equals native linear
composition of the two original exact comparisons, with their actual transported complexes.

Source: the proved original-vector raw homology composition law.
-/
theorem exactCoefficientHomologyLinearMap_comp_linear :
    exactCoefficientHomologyLinearMap (F ⋙ G) r S m =
      (exactCoefficientHomologyLinearMap G (r.map F) (S.map (exactCoefficientFunctor F)) m).comp
        (exactCoefficientHomologyLinearMap F r S m) := by
  apply LinearMap.ext
  exact exactCoefficientHomologyLinearMap_comp (r := r) (S := S) (m := m) (F := F) (G := G)

/-- **Composed original complex maps retain exact homology naturality.**
For original `b:S→T`, `c:T→U`, exact `F,r,m`, the raw exact comparison commutes
with the native homology composite `H_C(c)H_C(b)` and its actual exact target image.

Source: the original raw homology naturality and native functor map composition.
-/
theorem exactCoefficientHomologyLinearMap_naturality_comp
    {T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r U m (((coefficientHomologyFunctor r m).map c).hom
        (((coefficientHomologyFunctor r m).map b).hom h)) =
      ((coefficientHomologyFunctor (r.map F) m).map
          ((exactCoefficientFunctor F).mapShortComplex.map c)).hom
        (((coefficientHomologyFunctor (r.map F) m).map
          ((exactCoefficientFunctor F).mapShortComplex.map b)).hom
          (exactCoefficientHomologyLinearMap F r S m h)) := by
  rw [exactCoefficientHomologyLinearMap_naturality, exactCoefficientHomologyLinearMap_naturality]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
