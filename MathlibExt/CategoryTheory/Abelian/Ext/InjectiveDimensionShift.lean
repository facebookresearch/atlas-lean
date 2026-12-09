/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CovariantDeltaFunctor
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.DimensionShift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Covariant positive Ext dimension shifts

When an actual short exact sequence has injective middle object, native
postcomposition with its extension class is an isomorphism in every
positive Ext degree. The existing general δ-functor dimension-shift API
constructs the isomorphism from native Ext exactness and injective vanishing.

The coefficient objects and source maps are actual objects and morphisms;
no boundary isomorphism or injective replacement functor is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Native positive Ext vanishes on an actual injective coefficient object. -/
theorem isZero_extFunctorObj_injective_succ (X I : C) [Injective I] (n : ℕ) :
    IsZero ((extFunctorObj X (n + 1)).obj I) := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  change x = 0
  exact Ext.eq_zero_of_injective x

/-- The actual positive covariant boundary is an isomorphism when the middle object is injective. -/
def covariantDimensionShiftIso {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (X : C) (n : ℕ) :
    AddCommGrpCat.of (Ext X S.X₃ (n + 1)) ≅ AddCommGrpCat.of (Ext X S.X₁ (n + 2)) :=
  (covariantDeltaFunctor X).connectingIsoOfIsZeroMiddle (n + 1) ⟨S, hS⟩
    (isZero_extFunctorObj_injective_succ X S.X₂ n)
    (isZero_extFunctorObj_injective_succ X S.X₂ (n + 1))

/-- The covariant dimension shift retains actual postcomposition with the extension class. -/
@[simp]
theorem covariantDimensionShiftIso_hom {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (X : C) (n : ℕ) :
    (covariantDimensionShiftIso hS X n).hom =
      AddCommGrpCat.ofHom (hS.extClass.postcomp X rfl) :=
  (covariantDeltaFunctor X).connectingIsoOfIsZeroMiddle_hom (n + 1) ⟨S, hS⟩
    (isZero_extFunctorObj_injective_succ X S.X₂ n)
    (isZero_extFunctorObj_injective_succ X S.X₂ (n + 1))

/-- The same actual positive covariant boundary, as an additive equivalence. -/
def covariantDimensionShiftEquiv {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (X : C) (n : ℕ) : Ext X S.X₃ (n + 1) ≃+ Ext X S.X₁ (n + 2) :=
  (covariantDimensionShiftIso hS X n).addCommGroupIsoToAddEquiv

/-- Literal evaluation of the additive covariant boundary equivalence. -/
@[simp]
theorem covariantDimensionShiftEquiv_apply {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (X : C) (n : ℕ) (x : Ext X S.X₃ (n + 1)) :
    covariantDimensionShiftEquiv hS X n x = x.comp hS.extClass rfl := by
  change (covariantDimensionShiftIso hS X n).hom.hom x = _
  rw [covariantDimensionShiftIso_hom]
  rfl

/-- Actual positive postcomposition with the extension class reflects zero. -/
@[simp]
theorem covariant_comp_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (X : C) (n : ℕ) (x : Ext X S.X₃ (n + 1)) :
    x.comp hS.extClass rfl = 0 ↔ x = 0 :=
  (covariantDimensionShiftEquiv hS X n).map_eq_zero_iff

/-- Every actual source map commutes with the positive covariant boundary. -/
@[reassoc]
theorem covariantDimensionShiftIso_source_naturality {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] {X X' : C} (f : X ⟶ X') (n : ℕ) :
    AddCommGrpCat.ofHom ((Ext.mk₀ f).precomp S.X₃ (zero_add (n + 1))) ≫
        (covariantDimensionShiftIso hS X n).hom =
      (covariantDimensionShiftIso hS X' n).hom ≫
        AddCommGrpCat.ofHom ((Ext.mk₀ f).precomp S.X₁ (zero_add (n + 2))) := by
  rw [covariantDimensionShiftIso_hom, covariantDimensionShiftIso_hom]
  ext x
  change ((Ext.mk₀ f).comp x (zero_add (n + 1))).comp hS.extClass rfl =
    (Ext.mk₀ f).comp (x.comp hS.extClass rfl) (zero_add (n + 2))
  exact Ext.comp_assoc _ _ _ (zero_add (n + 1)) rfl (by simp)

/-- The actual covariant positive dimension shift is a natural isomorphism in the source object. -/
def covariantDimensionShiftNatIso {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (n : ℕ) :
    contravariantFunctor S.X₃ (n + 1) ≅ contravariantFunctor S.X₁ (n + 2) :=
  NatIso.ofComponents (fun X => covariantDimensionShiftIso hS X.unop n)
    (fun {_ _} f => covariantDimensionShiftIso_source_naturality hS f.unop n)

end CategoryTheory.Abelian.Ext
