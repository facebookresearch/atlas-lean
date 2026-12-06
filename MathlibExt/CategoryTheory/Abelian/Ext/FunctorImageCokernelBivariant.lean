/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientFamily
public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedUniversal

/-!
# Bivariant coefficient maps on mixed Ext-image quotients

A coefficient map into the source endpoint and a map out of the target
endpoint give an actual two-stage mixed quotient map. Its target coefficient
is their composite with the original coefficient; it is not a supplied
quotient comparison. Changing both sides commutes by native Yoneda
associativity, even when the coefficient transformations do not commute.
Universal mixed readers compute after the map by the same native pre/post
composition.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD uA

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G F₁ G₁ F₂ G₂ : C ⥤ D}
  [F.Additive] [G.Additive] [F₁.Additive] [G₁.Additive] [F₂.Additive] [G₂.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (α : F ⟶ G) (l : F₁ ⟶ F) (r : G ⟶ G₁)

/-- The coefficient induced by the two actual endpoint maps. -/
def bivariantCoefficient : F₁ ⟶ G₁ := (l ≫ α) ≫ r

/-- The actual bivariant mixed quotient map, built from its source and target cospan legs. -/
def bivariantMap (X Y : C) (n : ℕ) :
    MixedCokernel α X Y n →+ MixedCokernel (bivariantCoefficient α l r) X Y n :=
  (extendRight (l ≫ α) r X Y n).comp (extendLeft l α X Y n)

/-- The representative formula is the native pre/post composition with the two actual coefficient components. -/
@[simp]
theorem bivariantMap_mk (X Y : C) (n : ℕ)
    (z : Ext.{eD} (F.obj X) (G.obj Y) n) :
    bivariantMap α l r X Y n (z : MixedCokernel α X Y n) =
      (((Ext.mk₀ (l.app X)).comp z (zero_add n)).comp
        (Ext.mk₀ (r.app Y)) (add_zero n) :
          MixedCokernel (bivariantCoefficient α l r) X Y n) := rfl

/-- The bivariant map is natural over the endpoint family. -/
def bivariantFamilyMap (n : ℕ) : mixedFamily α n ⟶
    mixedFamily (bivariantCoefficient α l r) n :=
  extendLeftFamily l α n ≫ extendRightFamily (l ≫ α) r n

/-- Reversing the order of the two cospan stages gives the same native representative after the coefficient associator. -/
theorem bivariantMap_interchange (X Y : C) (n : ℕ)
    (q : MixedCokernel α X Y n) :
    bivariantMap α l r X Y n q =
      ((eqToHom (congrArg (fun a => mixedFamily a n) (Category.assoc l α r).symm)).app
        (Opposite.op X, Y)).hom
          (extendLeft l (α ≫ r) X Y n (extendRight α r X Y n q)) := by
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  have htransport {η η' : F₁ ⟶ G₁} (h : η = η')
      (a : Ext.{eD} (F₁.obj X) (G₁.obj Y) n) :
      ((eqToHom (congrArg (fun a => mixedFamily a n) h)).app (Opposite.op X, Y)).hom
        (a : MixedCokernel η X Y n) = (a : MixedCokernel η' X Y n) := by
    subst h
    rfl
  rw [bivariantMap_mk, extendRight_mk, extendLeft_mk, htransport]
  exact congrArg (fun a => (a : MixedCokernel (bivariantCoefficient α l r) X Y n))
    (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (l.app X)) z
      (Ext.mk₀ (r.app Y)) (zero_add n))

private theorem bivariantCoefficient_comp (l₂ : F₂ ⟶ F₁) (r₂ : G₁ ⟶ G₂) :
    bivariantCoefficient (bivariantCoefficient α l r) l₂ r₂ =
      bivariantCoefficient α (l₂ ≫ l) (r ≫ r₂) := by
  simp only [bivariantCoefficient, Category.assoc]

/-- Successive bivariant quotient maps compose by the actual source/target coefficient composites. -/
theorem bivariantMap_comp (l₂ : F₂ ⟶ F₁) (r₂ : G₁ ⟶ G₂)
    (X Y : C) (n : ℕ) (q : MixedCokernel α X Y n) :
    ((eqToHom (congrArg (fun a => mixedFamily a n)
      (bivariantCoefficient_comp α l r l₂ r₂))).app (Opposite.op X, Y)).hom
        (bivariantMap (bivariantCoefficient α l r) l₂ r₂ X Y n
          (bivariantMap α l r X Y n q)) =
      bivariantMap α (l₂ ≫ l) (r ≫ r₂) X Y n q := by
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  have htransport {η η' : F₂ ⟶ G₂} (h : η = η')
      (a : Ext.{eD} (F₂.obj X) (G₂.obj Y) n) :
      ((eqToHom (congrArg (fun a => mixedFamily a n) h)).app (Opposite.op X, Y)).hom
        (a : MixedCokernel η X Y n) = (a : MixedCokernel η' X Y n) := by
    subst h
    rfl
  rw [bivariantMap_mk, bivariantMap_mk, htransport, bivariantMap_mk]
  apply congrArg (fun a => (a : MixedCokernel
    (bivariantCoefficient α (l₂ ≫ l) (r ≫ r₂)) X Y n))
  simp only [NatTrans.comp_app]
  rw [← Ext.mk₀_comp_mk₀ (l₂.app X) (l.app X),
    ← Ext.mk₀_comp_mk₀ (r.app Y) (r₂.app Y)]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

section UniversalReader

variable {A : Type uA} [AddCommGroup A]

/-- A universal reader after the bivariant map is computed by its actual native pre/post reader. -/
theorem mixedDesc_bivariantMap (X Y : C) (n : ℕ)
    (f : Ext.{eD} (F₁.obj X) (G₁.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F₁).comp
        (Ext.mk₀ ((bivariantCoefficient α l r).app Y)) (add_zero n)) = 0)
    (z : Ext.{eD} (F.obj X) (G.obj Y) n) :
    mixedDesc (bivariantCoefficient α l r) X Y n f hf
      (bivariantMap α l r X Y n (z : MixedCokernel α X Y n)) =
      f (((Ext.mk₀ (l.app X)).comp z (zero_add n)).comp
        (Ext.mk₀ (r.app Y)) (add_zero n)) := by
  rw [bivariantMap_mk, mixedDesc_mk]

end UniversalReader

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
