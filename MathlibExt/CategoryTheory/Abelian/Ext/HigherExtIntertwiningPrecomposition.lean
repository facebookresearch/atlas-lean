/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Native Ext source precomposition under actual coefficient intertwiners

Actual coefficient representations into the opposite source-End rings give
native restricted SourceEnd modules. An original source morphism whose actual
coefficient squares commute gives a linear refinement of native Ext
precomposition. No linearity is supplied as a factory premise, and no new Ext
or source-module action is defined. Degree-zero identity classes detect the
necessity of each original coefficient intertwining equation.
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

/-- **Actual coefficient source squares give a linear refinement of native Ext precomposition.**
For actual `θ:B→End(M)ᵐᵒᵖ`, `θ':B→End(M')ᵐᵒᵖ`, source `u:M'→M`, and
the displayed original intertwining equations, the map is native `mk₀(u) ; α` on restricted modules.

Source: canonical SourceEnd modules, native scalar restriction, and original source coefficient
squares.
-/
def coefficientPrecomposition :
    (ModuleCat.restrictScalars θ).obj (object M n Y) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' n Y) :=
  ModuleCat.ofHom {
    toFun := fun α => (Ext.mk₀ u).comp α (zero_add n)
    map_add' := fun α β => Ext.comp_add (Ext.mk₀ u) α β (zero_add n)
    map_smul' := fun b α => by
      change (Ext.mk₀ u).comp ((Ext.mk₀ (θ b).unop.asHom).comp α (zero_add n)) (zero_add n) =
        (Ext.mk₀ (θ' b).unop.asHom).comp ((Ext.mk₀ u).comp α (zero_add n)) (zero_add n)
      rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, hu b] }

/-- **The actual coefficient-linear refinement retains native Ext source products.**
For actual `θ,θ',u,hu,Y,n,α`, the underlying Ext value is the original native
degree-zero source product `mk₀(u) ; α`, with no new coefficient action factory.

Source: native source product in the checked coefficient-linear module morphism.
-/
theorem coefficientPrecomposition_apply (α : Ext M Y n) :
    (coefficientPrecomposition θ θ' u hu Y n).hom α = (Ext.mk₀ u).comp α (zero_add n) := rfl

/-- **The actual coefficient-linear source refinement is unique on native Ext values.**
For actual `θ,θ',u,hu,Y,n`, any module morphism with the same original native
precomposition values equals the refinement built from the original coefficient squares.

Source: native module-morphism and linear-map extensionality.
-/
theorem coefficientPrecomposition_unique
    (f : (ModuleCat.restrictScalars θ).obj (object M n Y) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' n Y))
    (hf : ∀ α : Ext M Y n, f.hom α = (Ext.mk₀ u).comp α (zero_add n)) :
    f = coefficientPrecomposition θ θ' u hu Y n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact hf

/-- **Native degree-zero identity covariance is exactly the original coefficient source square.**
For actual `θ,θ',u,b`, precomposition of the original identity Ext class
commutes with that coefficient action iff `(θ' b).unop≫u=u≫(θ b).unop` as actual source morphisms.

Source: native degree-zero Ext/Hom injectivity and canonical SourceEnd identity action.
-/
theorem coefficientIdentity_covariance_iff (b : B) :
    (Ext.mk₀ u).comp (act M M 0 (θ b) (Ext.mk₀ (𝟙 M))) (zero_add 0) =
        act M' M 0 (θ' b) ((Ext.mk₀ u).comp (Ext.mk₀ (𝟙 M)) (zero_add 0)) ↔
      (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom := by
  rw [act_mk₀, Category.comp_id, Ext.comp_mk₀_id, act_mk₀, Ext.mk₀_comp_mk₀]
  constructor
  · intro hb
    exact ((Ext.mk₀_bijective M' M).injective hb).symm
  · intro hb
    exact congrArg Ext.mk₀ hb.symm

/-- **A native degree-zero coefficient-linear refinement forces the original source intertwiners.**
For actual `θ,θ',u`, a module morphism agreeing with native source products at
target `M` and degree zero satisfies every original coefficient source square.

Source: native module scalar preservation and the actual degree-zero identity covariance criterion.
-/
theorem coefficientPrecomposition_intertwining_necessary
    (f : (ModuleCat.restrictScalars θ).obj (object M 0 M) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' 0 M))
    (hf : ∀ α : Ext M M 0, f.hom α = (Ext.mk₀ u).comp α (zero_add 0)) :
    ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom := by
  intro b
  apply (coefficientIdentity_covariance_iff θ θ' u b).mp
  have hb := f.hom.map_smul b (Ext.mk₀ (𝟙 M))
  change f.hom (act M M 0 (θ b) (Ext.mk₀ (𝟙 M))) =
    act M' M 0 (θ' b) (f.hom (Ext.mk₀ (𝟙 M))) at hb
  rw [hf, hf] at hb
  exact hb

include hu in
/-- **Original coefficient source intertwiners compose in the actual categorical order.**
For actual `θ,θ',θ'',u:M'→M,v:M''→M'`, the two original coefficient squares
give `(θ'' b).unop≫(v≫u)=(v≫u)≫(θ b).unop` for each coefficient `b`.

Source: actual coefficient source squares and native categorical associativity.
-/
theorem coefficientIntertwining_comp
    {M'' : C} (θ'' : B →+* (End M'')ᵐᵒᵖ) (v : M'' ⟶ M')
    (hv : ∀ b : B, (θ'' b).unop.asHom ≫ v = v ≫ (θ' b).unop.asHom) :
    ∀ b : B, (θ'' b).unop.asHom ≫ (v ≫ u) = (v ≫ u) ≫ (θ b).unop.asHom := by
  intro b
  calc
    (θ'' b).unop.asHom ≫ (v ≫ u) = ((θ'' b).unop.asHom ≫ v) ≫ u :=
      (Category.assoc _ _ _).symm
    _ = (v ≫ (θ' b).unop.asHom) ≫ u := by rw [hv b]
    _ = v ≫ ((θ' b).unop.asHom ≫ u) := Category.assoc _ _ _
    _ = v ≫ (u ≫ (θ b).unop.asHom) := by rw [hu b]
    _ = (v ≫ u) ≫ (θ b).unop.asHom := (Category.assoc _ _ _).symm

end CategoryTheory.Abelian.Ext.SourceEnd
