/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningTransformations

/-!
# Native scalar restriction of checked higher Ext source refinements

An original coefficient ring homomorphism restricts the actual coefficient
representations and their source intertwining equations. Native
`restrictScalarsComp` identifies the iterated restricted module objects. The
checked source and higher quotient maps commute with those actual identity
charts, retaining the original Ext precomposition and coefficient source data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w uB uD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {B : Type uB} [Ring B] {D : Type uD} [Ring D] {M M' : C}
  (θ : D →+* (End M)ᵐᵒᵖ) (θ' : D →+* (End M')ᵐᵒᵖ) (u : M' ⟶ M)
  (hu : ∀ d : D, (θ' d).unop.asHom ≫ u = u ≫ (θ d).unop.asHom)
  (χ : B →+* D) (Y : C) (n : ℕ)

include hu in
/-- **Original scalar restriction preserves the actual coefficient source intertwining equation.**
For actual `θ,θ',u,hu,χ:B→D`, each original coefficient `χ(b)` retains its
source square under the native representation compositions `θ.comp χ,θ'.comp χ`.

Source: original coefficient source equations and native ring-hom composition.
-/
theorem coefficientIntertwining_restrict :
    ∀ b : B, ((θ'.comp χ) b).unop.asHom ≫ u = u ≫ ((θ.comp χ) b).unop.asHom := by
  intro b
  exact hu (χ b)

/-- **The native restriction-composition chart retains each actual Ext coefficient vector.**
For actual `θ,χ,Y,n`, the canonical chart identifies the representation
composition with the iterated scalar restriction of the existing SourceEnd object.

Source: native `ModuleCat.restrictScalarsComp` on the actual canonical source-End module.
-/
def coefficientExtRestrictionIso :
    (ModuleCat.restrictScalars (θ.comp χ)).obj (object M n Y) ≅
      (ModuleCat.restrictScalars χ).obj ((ModuleCat.restrictScalars θ).obj (object M n Y)) :=
  (ModuleCat.restrictScalarsComp χ θ).app (object M n Y)

/-- **The actual coefficient-linear Ext source map commutes with native scalar restriction.**
For actual `θ,θ',u,hu,χ,Y,n`, the source refinement under composed
representations is the iterated native scalar restriction of the original source map.

Source: checked source coefficient refinements and native restriction-composition identity charts.
-/
theorem coefficientPrecomposition_restrict_naturality :
    (coefficientExtRestrictionIso θ χ Y n).hom ≫
        (ModuleCat.restrictScalars χ).map (coefficientPrecomposition θ θ' u hu Y n) =
      coefficientPrecomposition (θ.comp χ) (θ'.comp χ) u
        (coefficientIntertwining_restrict θ θ' u hu χ) Y n ≫
          (coefficientExtRestrictionIso θ' χ Y n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  rfl

/-- **The actual higher lift quotient has its native restriction-composition chart.**
For actual `θ,χ,S,n`, the two restricted quotient objects retain the original
source-End higher lift quotient and its actual additive class representatives.

Source: native scalar restriction composition on the reviewed higher lift quotient module.
-/
def coefficientLiftRestrictionIso (S : ShortComplex C) :
    (ModuleCat.restrictScalars (θ.comp χ)).obj (shortExactLiftQuotient M S n) ≅
      (ModuleCat.restrictScalars χ).obj
        ((ModuleCat.restrictScalars θ).obj (shortExactLiftQuotient M S n)) :=
  (ModuleCat.restrictScalarsComp χ θ).app (shortExactLiftQuotient M S n)

/-- **The actual coefficient-linear higher quotient source map commutes with native restriction.**
For actual `θ,θ',u,hu,χ,S,n`, the composed-representation refinement and the
iterated restricted original refinement retain the same native higher quotient source values.

Source: checked higher quotient source maps and native restriction-composition charts.
-/
theorem coefficientLiftPrecomposition_restrict_naturality (S : ShortComplex C) :
    (coefficientLiftRestrictionIso θ χ n S).hom ≫
        (ModuleCat.restrictScalars χ).map (coefficientLiftPrecomposition θ θ' u hu S n) =
      coefficientLiftPrecomposition (θ.comp χ) (θ'.comp χ) u
        (coefficientIntertwining_restrict θ θ' u hu χ) S n ≫
          (coefficientLiftRestrictionIso θ' χ n S).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  rfl

/-- **Original scalar restriction retains the actual degree-zero necessity of coefficient squares.**
For actual `θ,θ',u,χ,b`, the native degree-zero identity source covariance
under composed representations is exactly the original square for coefficient `χ(b)`.

Source: checked degree-zero identity covariance criterion and native representation composition.
-/
theorem coefficientIdentity_restrict_covariance_iff (b : B) :
    (Ext.mk₀ u).comp (act M M 0 ((θ.comp χ) b) (Ext.mk₀ (𝟙 M))) (zero_add 0) =
        act M' M 0 ((θ'.comp χ) b) ((Ext.mk₀ u).comp (Ext.mk₀ (𝟙 M)) (zero_add 0)) ↔
      (θ' (χ b)).unop.asHom ≫ u = u ≫ (θ (χ b)).unop.asHom :=
  coefficientIdentity_covariance_iff (θ.comp χ) (θ'.comp χ) u b

end CategoryTheory.Abelian.Ext.SourceEnd
