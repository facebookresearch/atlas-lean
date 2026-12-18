/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningExistence

/-!
# Actual degree-zero detection of coefficient source morphisms

The checked coefficient source refinement at target `M` and degree zero reads
the original source morphism by the native identity Ext class. It therefore
detects source zero and equality, and the degree-zero natural transformation
retains the same actual source data. No faithfulness in higher degree or at
other fixed targets is asserted; the nonflat integer client has a nonzero
source map which kills particular nonzero native Ext classes.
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

/-- **The actual degree-zero identity Ext class reads the original coefficient source morphism.**
For actual `θ,θ',u,hu`, the native identity at target `M` maps to `Ext.mk₀ u`
under the checked coefficient-linear source refinement.

Source: native source precomposition and degree-zero Yoneda identity.
-/
theorem coefficientPrecomposition_identity_value :
    (coefficientPrecomposition θ θ' u hu M 0).hom (Ext.mk₀ (𝟙 M)) = Ext.mk₀ u :=
  Ext.comp_mk₀_id (Ext.mk₀ u)

/-- **Zero of the actual degree-zero identity-target refinement is exactly original source zero.**
For actual `θ,θ',u,hu`, module morphism zero kills the identity Ext readout,
whose native degree-zero Ext/Hom criterion reflects `u=0`.

Source: actual native identity readout and degree-zero Ext zero criterion.
-/
theorem coefficientPrecomposition_identity_zero_iff :
    coefficientPrecomposition θ θ' u hu M 0 = 0 ↔ u = 0 := by
  constructor
  · intro hf
    have hv := congrArg (fun f : (ModuleCat.restrictScalars θ).obj (object M 0 M) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' 0 M) => f.hom (Ext.mk₀ (𝟙 M))) hf
    rw [coefficientPrecomposition_identity_value] at hv
    exact Ext.mk₀_eq_zero_iff.mp hv
  · intro hu'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change (Ext.mk₀ u).comp α (zero_add 0) = 0
    rw [hu', Ext.mk₀_zero]
    exact Ext.zero_comp M' 0 α 0 (zero_add 0)

/-- **The actual degree-zero identity-target refinement reflects original source equality.**
For actual `θ,θ',u,v,hu,hv`, equality of the two checked module morphisms reads
the same native identity Ext class, which determines the original source arrow.

Source: actual coefficient source identity readout and native degree-zero Ext injectivity.
-/
theorem coefficientPrecomposition_identity_eq_iff
    (v : M' ⟶ M) (hv : ∀ b : B, (θ' b).unop.asHom ≫ v = v ≫ (θ b).unop.asHom) :
    coefficientPrecomposition θ θ' u hu M 0 = coefficientPrecomposition θ θ' v hv M 0 ↔ u = v := by
  constructor
  · intro h
    have he := congrArg (fun f : (ModuleCat.restrictScalars θ).obj (object M 0 M) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' 0 M) => f.hom (Ext.mk₀ (𝟙 M))) h
    rw [coefficientPrecomposition_identity_value, coefficientPrecomposition_identity_value] at he
    exact (Ext.mk₀_bijective M' M).injective he
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change (Ext.mk₀ u).comp α (zero_add 0) = (Ext.mk₀ v).comp α (zero_add 0)
    rw [h]

/-- **Equality of the actual degree-zero source transformations is original coefficient source
equality.**
For actual `θ,θ',u,v,hu,hv`, the target-`M` identity Ext component detects
source equality; conversely all original native precomposition values then agree.

Source: checked source transformations and exact degree-zero identity-target detection.
-/
theorem coefficientPrecompositionTransformation_zero_degree_eq_iff
    (v : M' ⟶ M) (hv : ∀ b : B, (θ' b).unop.asHom ≫ v = v ≫ (θ b).unop.asHom) :
    coefficientPrecompositionTransformation θ θ' u hu 0 =
      coefficientPrecompositionTransformation θ θ' v hv 0 ↔ u = v := by
  constructor
  · intro h
    exact (coefficientPrecomposition_identity_eq_iff θ θ' u hu v hv).mp
      (NatTrans.congr_app h M)
  · intro h
    apply NatTrans.ext
    funext Y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change (Ext.mk₀ u).comp α (zero_add 0) = (Ext.mk₀ v).comp α (zero_add 0)
    rw [h]

end CategoryTheory.Abelian.Ext.SourceEnd
