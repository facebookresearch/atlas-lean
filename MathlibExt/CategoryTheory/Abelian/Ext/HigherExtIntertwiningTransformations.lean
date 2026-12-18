/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningKernelCharts

/-!
# Natural coefficient-linear higher Ext source refinements

The checked native source refinements give natural transformations of the
scalar-restricted SourceEnd target functors and higher lift quotient functors.
Identity and composition retain native precomposition and original coefficient
squares. These constructions reuse the native functors and restrictions; no
coefficient object, Ext action, or source module factory is duplicated.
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
  (n : ℕ)

/-- **Actual source intertwiners give a natural transformation of restricted SourceEnd target
functors.**
For actual `θ,θ',u,hu,n`, each target object receives the checked native
source precomposition, and original target maps retain the actual coefficient-linear square.

Source: checked coefficient source refinement and actual native target naturality.
-/
def coefficientPrecompositionTransformation :
    functor M n ⋙ ModuleCat.restrictScalars θ ⟶
      functor M' n ⋙ ModuleCat.restrictScalars θ' where
  app Y := coefficientPrecomposition θ θ' u hu Y n
  naturality f := coefficientPrecomposition_target_naturality θ θ' u hu _ n f

/-- **The actual coefficient source identity transformation is the native functor identity.**
For actual `θ,n`, original coefficient squares for `𝟙 M` are identities, and
native degree-zero Ext precomposition fixes every actual target module value.

Source: checked native coefficient source identity and natural-transformation app extensionality.
-/
theorem coefficientPrecompositionTransformation_id :
    coefficientPrecompositionTransformation θ θ (𝟙 M)
      (by intro b; simp only [Category.comp_id, Category.id_comp]) n =
        𝟙 (functor M n ⋙ ModuleCat.restrictScalars θ) := by
  apply NatTrans.ext
  funext Y
  exact coefficientPrecomposition_id θ Y n

/-- **Actual coefficient source transformations retain original contravariant composition.**
For actual `θ,θ',θ'',u:M'→M,v:M''→M'` and their coefficient squares, the
transformation of `v≫u` is native precomposition by `u` and then by `v`.

Source: checked source-square composition and actual coefficient-linear target maps.
-/
theorem coefficientPrecompositionTransformation_comp
    {M'' : C} (θ'' : B →+* (End M'')ᵐᵒᵖ) (v : M'' ⟶ M')
    (hv : ∀ b : B, (θ'' b).unop.asHom ≫ v = v ≫ (θ' b).unop.asHom) :
    coefficientPrecompositionTransformation θ θ'' (v ≫ u)
        (coefficientIntertwining_comp θ θ' u hu θ'' v hv) n =
      coefficientPrecompositionTransformation θ θ' u hu n ≫
        coefficientPrecompositionTransformation θ' θ'' v hv n := by
  apply NatTrans.ext
  funext Y
  exact coefficientPrecomposition_comp θ θ' u hu Y n θ'' v hv

/-- **Actual coefficient source intertwiners give a natural transformation of higher quotient
functors.**
For actual `θ,θ',u,hu,n`, the maps are checked coefficient-linear refinements
of the native higher projection-lift quotient source maps on original short complexes.

Source: checked higher quotient source refinement and actual original-sequence naturality.
-/
def coefficientLiftPrecompositionTransformation :
    shortExactLiftQuotientFunctor M n ⋙ ModuleCat.restrictScalars θ ⟶
      shortExactLiftQuotientFunctor M' n ⋙ ModuleCat.restrictScalars θ' where
  app S := coefficientLiftPrecomposition θ θ' u hu S n
  naturality φ := coefficientLiftPrecomposition_naturality θ θ' u hu _ n φ

/-- **The actual coefficient-linear quotient identity map is the native module identity.**
For actual `θ,n,S`, native source identity fixes each original higher quotient
class under the restricted canonical SourceEnd module action.

Source: native higher quotient source identity and checked coefficient refinement values.
-/
theorem coefficientLiftPrecomposition_id (S : ShortComplex C) :
    coefficientLiftPrecomposition θ θ (𝟙 M)
      (by intro b; simp only [Category.comp_id, Category.id_comp]) S n =
        𝟙 ((ModuleCat.restrictScalars θ).obj (shortExactLiftQuotient M S n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact shortExactLiftSourceMap_id M S n

/-- **Actual coefficient-linear quotient source maps retain original ordered composition.**
For actual `θ,θ',θ'',u,v,hu,hv,n,S`, the native higher quotient map of `v≫u`
is first source precomposition by `u` and then by `v`, with coefficient squares composed.

Source: native higher quotient source composition and checked coefficient-linear refinements.
-/
theorem coefficientLiftPrecomposition_comp
    {M'' : C} (θ'' : B →+* (End M'')ᵐᵒᵖ) (v : M'' ⟶ M')
    (hv : ∀ b : B, (θ'' b).unop.asHom ≫ v = v ≫ (θ' b).unop.asHom)
    (S : ShortComplex C) :
    coefficientLiftPrecomposition θ θ'' (v ≫ u)
        (coefficientIntertwining_comp θ θ' u hu θ'' v hv) S n =
      coefficientLiftPrecomposition θ θ' u hu S n ≫
        coefficientLiftPrecomposition θ' θ'' v hv S n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact shortExactLiftSourceMap_comp M S n u v

/-- **The actual coefficient-linear quotient source identity transformation is the native
identity.**
For actual `θ,n`, every original short-complex quotient value is fixed by
native source identity precomposition with its actual coefficient source squares.

Source: checked coefficient-linear quotient identity and app-function extensionality.
-/
theorem coefficientLiftPrecompositionTransformation_id :
    coefficientLiftPrecompositionTransformation θ θ (𝟙 M)
      (by intro b; simp only [Category.comp_id, Category.id_comp]) n =
        𝟙 (shortExactLiftQuotientFunctor M n ⋙ ModuleCat.restrictScalars θ) := by
  apply NatTrans.ext
  funext S
  exact coefficientLiftPrecomposition_id θ n S

/-- **Actual higher quotient source transformations retain original ordered composition.**
For actual `θ,θ',θ'',u,v,hu,hv,n`, the two coefficient-linear source
transformations compose to the native source quotient map of `v≫u`.

Source: checked coefficient-linear quotient composition and app-function extensionality.
-/
theorem coefficientLiftPrecompositionTransformation_comp
    {M'' : C} (θ'' : B →+* (End M'')ᵐᵒᵖ) (v : M'' ⟶ M')
    (hv : ∀ b : B, (θ'' b).unop.asHom ≫ v = v ≫ (θ' b).unop.asHom) :
    coefficientLiftPrecompositionTransformation θ θ'' (v ≫ u)
        (coefficientIntertwining_comp θ θ' u hu θ'' v hv) n =
      coefficientLiftPrecompositionTransformation θ θ' u hu n ≫
        coefficientLiftPrecompositionTransformation θ' θ'' v hv n := by
  apply NatTrans.ext
  funext S
  exact coefficientLiftPrecomposition_comp θ θ' u hu n θ'' v hv S

end CategoryTheory.Abelian.Ext.SourceEnd
