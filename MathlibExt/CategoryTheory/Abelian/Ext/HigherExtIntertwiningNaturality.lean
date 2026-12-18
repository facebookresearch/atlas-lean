/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningPrecomposition
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndShortExactBoundary

/-!
# Actual coefficient-linear precomposition laws and higher boundary naturality

The native source refinement built from actual coefficient source squares is
natural for original target morphisms. Identity and composition retain the
same native Ext source products. Native scalar restriction of the actual
degree-raising boundary gives the coefficient-linear higher boundary square,
earned from Yoneda associativity rather than supplied as an input equation.
The short-exact boundary prerequisite is now source-reviewed and positively
published on the actual #59093 parent; the present refinement remains private.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {B : Type uB} [Ring B] {M M' : C}
  (θ : B →+* (End M)ᵐᵒᵖ) (θ' : B →+* (End M')ᵐᵒᵖ) (u : M' ⟶ M)
  (hu : ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom)
  (Y : C) (n : ℕ)

/-- **Actual coefficient-linear source precomposition is natural for original target morphisms.**
For actual `θ,θ',u,hu,n,f:Y→Y'`, the restricted SourceEnd target maps commute
with the native source refinement, over the actual fixed coefficient ring `B`.

Source: native Ext source/target associativity and canonical scalar-restricted target maps.
-/
theorem coefficientPrecomposition_target_naturality
    {Y' : C} (f : Y ⟶ Y') :
    (ModuleCat.restrictScalars θ).map ((functor M n).map f) ≫
        coefficientPrecomposition θ θ' u hu Y' n =
      coefficientPrecomposition θ θ' u hu Y n ≫
        (ModuleCat.restrictScalars θ').map ((functor M' n).map f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change (Ext.mk₀ u).comp (α.comp (Ext.mk₀ f) (add_zero n)) (zero_add n) =
    ((Ext.mk₀ u).comp α (zero_add n)).comp (Ext.mk₀ f) (add_zero n)
  exact (Ext.comp_assoc (Ext.mk₀ u) α (Ext.mk₀ f)
    (zero_add n) (add_zero n) (by simp)).symm

/-- **The actual coefficient-linear identity source refinement is the native module identity.**
For actual `θ,Y,n`, the original identity intertwines every represented
coefficient, and native Ext source identity fixes all original restricted-module classes.

Source: actual source identity squares and native Yoneda identity.
-/
theorem coefficientPrecomposition_id :
    coefficientPrecomposition θ θ (𝟙 M)
      (by intro b; simp only [Category.comp_id, Category.id_comp]) Y n =
        𝟙 ((ModuleCat.restrictScalars θ).obj (object M n Y)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact Ext.mk₀_id_comp α

/-- **Actual coefficient-linear source refinements retain original ordered composition.**
For actual `θ,θ',θ'',u:M'→M,v:M''→M'` and their original coefficient source
squares, the refinement of `v≫u` is first precomposition by `u` and then by `v`.

Source: earned source-square composition and native degree-zero Yoneda source composition.
-/
theorem coefficientPrecomposition_comp
    {M'' : C} (θ'' : B →+* (End M'')ᵐᵒᵖ) (v : M'' ⟶ M')
    (hv : ∀ b : B, (θ'' b).unop.asHom ≫ v = v ≫ (θ' b).unop.asHom) :
    coefficientPrecomposition θ θ'' (v ≫ u)
        (coefficientIntertwining_comp θ θ' u hu θ'' v hv) Y n =
      coefficientPrecomposition θ θ' u hu Y n ≫
        coefficientPrecomposition θ' θ'' v hv Y n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact (Ext.mk₀_comp_mk₀_assoc v u α).symm

/-- **Actual coefficient-linear source precomposition commutes with the restricted higher
boundary.**
For actual `θ,θ',u,hu,S,hS,n`, native scalar restriction retains the End-linear
degree-raising boundary, and the original source refinement gives its coefficient-linear square.

Source: native scalar restriction and the actual short-exact Ext source-boundary equation.
-/
theorem coefficientPrecomposition_boundary_naturality
    (S : ShortComplex C) (hS : S.ShortExact) :
    (ModuleCat.restrictScalars θ).map (shortExactBoundary M S hS n) ≫
        coefficientPrecomposition θ θ' u hu S.X₁ (n + 1) =
      coefficientPrecomposition θ θ' u hu S.X₃ n ≫
        (ModuleCat.restrictScalars θ').map (shortExactBoundary M' S hS n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact (shortExactBoundary_precomp M S hS n u α).symm

end CategoryTheory.Abelian.Ext.SourceEnd
