/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherCoefficientNaturality

/-!
# Actual coefficient-linear maps of higher Ext lift quotients

The native additive source map of the reviewed higher lift quotient becomes a
module morphism after actual coefficient source squares are checked. Its
scalar law is proved on original Ext representatives using the native linear
source refinement, not assumed. Original sequence maps and actual boundary
image charts commute with those coefficient-linear quotient maps. All module
objects are native restrictions of the existing SourceEnd structures.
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
  (S : ShortComplex C) (n : ℕ)

/-- **Actual source intertwiners refine the native higher lift quotient map to a module morphism.**
For actual `θ,θ',u,hu,S,n`, the two objects are native scalar restrictions of
the canonical source-End lift quotients; their underlying map is native source precomposition.

Source: actual checked coefficient refinement, native higher quotient source maps, and scalar
restriction.
-/
def coefficientLiftPrecomposition :
    (ModuleCat.restrictScalars θ).obj (shortExactLiftQuotient M S n) ⟶
      (ModuleCat.restrictScalars θ').obj (shortExactLiftQuotient M' S n) :=
  ModuleCat.ofHom {
    toFun := shortExactLiftSourceMap M S n u
    map_add' := (shortExactLiftSourceMap M S n u).map_add
    map_smul' := fun b q => by
      refine Quotient.inductionOn' q ?_
      intro α
      change (Submodule.Quotient.mk ((Ext.mk₀ u).comp
        (act M S.X₃ n (θ b) α) (zero_add n)) : shortExactLiftQuotient M' S n) =
          Submodule.Quotient.mk (act M' S.X₃ n (θ' b) ((Ext.mk₀ u).comp α (zero_add n)))
      have hb := (coefficientPrecomposition θ θ' u hu S.X₃ n).hom.map_smul b α
      change (Ext.mk₀ u).comp (act M S.X₃ n (θ b) α) (zero_add n) =
        act M' S.X₃ n (θ' b) ((Ext.mk₀ u).comp α (zero_add n)) at hb
      exact congrArg (fun β : Ext M' S.X₃ n =>
        (Submodule.Quotient.mk β : shortExactLiftQuotient M' S n)) hb }

/-- **The actual coefficient-linear lift quotient refinement retains native source values.**
For actual `θ,θ',u,hu,S,n,q`, its underlying quotient value is the original
native additive source map, with no different quotient or module action introduced.

Source: the native higher quotient source map in the checked coefficient-linear refinement.
-/
theorem coefficientLiftPrecomposition_apply (q : shortExactLiftQuotient M S n) :
    (coefficientLiftPrecomposition θ θ' u hu S n).hom q = shortExactLiftSourceMap M S n u q := rfl

/-- **The actual coefficient-linear higher quotient source refinement is unique.**
For actual `θ,θ',u,hu,S,n`, a module morphism agreeing on every original
quotient class with the native source map equals the checked refinement.

Source: native module-morphism and linear-map extensionality.
-/
theorem coefficientLiftPrecomposition_unique
    (f : (ModuleCat.restrictScalars θ).obj (shortExactLiftQuotient M S n) ⟶
      (ModuleCat.restrictScalars θ').obj (shortExactLiftQuotient M' S n))
    (hf : ∀ q : shortExactLiftQuotient M S n, f.hom q = shortExactLiftSourceMap M S n u q) :
    f = coefficientLiftPrecomposition θ θ' u hu S n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact hf

/-- **The actual coefficient-linear quotient refinement retains native Ext representatives.**
For actual `θ,θ',u,hu,S,n,α`, the source quotient representative maps to the
native class of `mk₀(u) ; α` in the scalar-restricted target quotient.

Source: native higher quotient source representative formula.
-/
theorem coefficientLiftPrecomposition_mk (α : Ext M S.X₃ n) :
    (coefficientLiftPrecomposition θ θ' u hu S n).hom (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk ((Ext.mk₀ u).comp α (zero_add n)) := rfl

/-- **Actual coefficient-linear quotient refinements commute with original short-complex maps.**
For actual `θ,θ',u,hu,S,n,φ:S→T`, native scalar restrictions retain the
original third-arrow quotient maps and their actual additive source-coefficient square.

Source: reviewed native higher quotient source/sequence naturality.
-/
theorem coefficientLiftPrecomposition_naturality
    {T : ShortComplex C} (φ : S ⟶ T) :
    (ModuleCat.restrictScalars θ).map (ModuleCat.ofHom (shortExactLiftQuotientMap M φ n)) ≫
        coefficientLiftPrecomposition θ θ' u hu T n =
      coefficientLiftPrecomposition θ θ' u hu S n ≫
        (ModuleCat.restrictScalars θ').map
          (ModuleCat.ofHom (shortExactLiftQuotientMap M' φ n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  exact shortExactLiftSourceMap_naturality M S n u φ q

variable (hS : S.ShortExact)

/-- **Actual source intertwiners refine the native higher boundary-image coefficient map.**
For actual `θ,θ',u,hu,S,hS,n`, native source products preserve the actual
boundary image by the reviewed boundary square; the scalar law uses checked original intertwiners.

Source: actual native boundary source square and checked coefficient-linear source precomposition.
-/
def coefficientBoundaryImagePrecomposition :
    (ModuleCat.restrictScalars θ).obj
        (ModuleCat.of (End M)ᵐᵒᵖ (shortExactBoundary M S hS n).hom.range) ⟶
      (ModuleCat.restrictScalars θ').obj
        (ModuleCat.of (End M')ᵐᵒᵖ (shortExactBoundary M' S hS n).hom.range) :=
  ModuleCat.ofHom {
    toFun := fun α => ⟨(Ext.mk₀ u).comp α.val (zero_add (n + 1)), by
      obtain ⟨β, hβ⟩ := α.property
      exact ⟨(Ext.mk₀ u).comp β (zero_add n),
        (shortExactBoundary_precomp M S hS n u β).trans
          (congrArg (fun γ => (Ext.mk₀ u).comp γ (zero_add (n + 1))) hβ)⟩
    map_add' := fun α β => Subtype.ext (Ext.comp_add (Ext.mk₀ u) α.val β.val (zero_add (n + 1)))
    map_smul' := fun b α => Subtype.ext
      ((coefficientPrecomposition θ θ' u hu S.X₁ (n + 1)).hom.map_smul b α.val) }

/-- **The coefficient-linear boundary-image refinement retains native source product values.**
For actual `θ,θ',u,hu,S,hS,n,α`, the underlying target Ext vector is native
precomposition of the actual source boundary-image value by `u`.

Source: the native source product in the checked coefficient-linear boundary-image map.
-/
theorem coefficientBoundaryImagePrecomposition_val
    (α : (shortExactBoundary M S hS n).hom.range) :
    ((coefficientBoundaryImagePrecomposition θ θ' u hu S n hS).hom α).val =
      (Ext.mk₀ u).comp α.val (zero_add (n + 1)) := rfl

/-- **Actual coefficient-linear higher quotient refinements retain the earned boundary-image
chart.**
For actual `θ,θ',u,hu,S,hS,n`, scalar restriction of the proved quotient
chart commutes with the actual coefficient-linear source map and its boundary-image refinement.

Source: reviewed higher quotient/source coefficient naturality and checked module refinements.
-/
theorem coefficientLiftQuotientEquiv_naturality :
    (ModuleCat.restrictScalars θ).map
        (ModuleCat.ofHom (shortExactLiftQuotientEquiv M S hS n).toLinearMap) ≫
          coefficientBoundaryImagePrecomposition θ θ' u hu S n hS =
      coefficientLiftPrecomposition θ θ' u hu S n ≫
        (ModuleCat.restrictScalars θ').map
          (ModuleCat.ofHom (shortExactLiftQuotientEquiv M' S hS n).toLinearMap) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  exact (shortExactLiftQuotientEquiv_precomp M S n u hS q).symm

end CategoryTheory.Abelian.Ext.SourceEnd
