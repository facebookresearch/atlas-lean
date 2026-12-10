/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua, Avocado
module
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor
public import MathlibExt.CategoryTheory.Abelian.Injective.HorseshoeComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaPrecomposition

/-!
# Endpoint choices in right-derived connecting maps

For a short exact sequence in an abelian category, endpoint injective
resolutions give compatible horseshoe data. Maps of short exact
sequences lift to maps between these data for any endpoint choices.
For an additive functor into an abelian category, the resulting
right-derived boundaries commute with the sequence maps and equal
the canonical connecting transformation for every endpoint choice.
These endpoint statements specialize the comparison and connecting
maps of general compatible horseshoe data.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v u' v'

namespace CategoryTheory.Functor.RightDerived
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Let `C` be abelian, `S,T` short exact sequences and `α : S → T`.
Choose injective resolutions of the left and right endpoints of each.
The endpoint comparison lifts `α` to a morphism of the two compatible
injective horseshoes by the general comparison with specified endpoint
maps, using the native resolution lifts of `α₁` and `α₃`. -/
def HorseshoeData.endpointComparison
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃)
    (J₁ : InjectiveResolution T.X₁) (J₃ : InjectiveResolution T.X₃) (α : S ⟶ T) :
    HorseshoeData.Hom (HorseshoeData.ofEndpoints S hS I₁ I₃)
      (HorseshoeData.ofEndpoints T hT J₁ J₃) α :=
  HorseshoeData.comparisonWithEndpoints
    (HorseshoeData.ofEndpoints S hS I₁ I₃)
    (HorseshoeData.ofEndpoints T hT J₁ J₃) α
    (InjectiveResolution.descHom α.τ₁ I₁ J₁)
    (InjectiveResolution.descHom α.τ₃ I₃ J₃)

/-- Let `C,D` be abelian, with injective resolutions in `C`, and
`F : C → D` additive. For `α : S → T` between short exact sequences
and any endpoint injective resolutions, their boundaries satisfy
`δ_S,n ≫ R^(n+1)F(α₁) = R^nF(α₃) ≫ δ_T,n`, by naturality of
the connecting maps for compatible horseshoe data. -/
theorem endpointDelta_naturality (F : C ⥤ D) [F.Additive]
    (n : ℕ) {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃)
    (J₁ : InjectiveResolution T.X₁) (J₃ : InjectiveResolution T.X₃) (α : S ⟶ T) :
    RightDerivedDelta.RDdelta F n S hS I₁ I₃ ≫ (F.rightDerived (n + 1)).map α.τ₁ =
      (F.rightDerived n).map α.τ₃ ≫ RightDerivedDelta.RDdelta F n T hT J₁ J₃ :=
  (HorseshoeData.endpointComparison hS hT I₁ I₃ J₁ J₃ α).delta_naturality
    F n (n + 1) rfl

/-- Let `C,D` be abelian, with injective resolutions in `C`,
`F : C → D` additive and `S` short exact. Any two choices of
injective resolutions of the endpoints give the same right-derived
boundary in degree `n`, by independence of compatible horseshoe data. -/
theorem endpointDelta_eq (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ J₁ : InjectiveResolution S.X₁) (I₃ J₃ : InjectiveResolution S.X₃) :
    RightDerivedDelta.RDdelta F n S hS I₁ I₃ = RightDerivedDelta.RDdelta F n S hS J₁ J₃ :=
  (HorseshoeData.ofEndpoints S hS I₁ I₃).delta_eq n
    (HorseshoeData.ofEndpoints S hS J₁ J₃)

/-- Let `C,D` be abelian, with injective resolutions in `C`,
`F : C → D` additive, `S : X₁ → X₂ → X₃` short exact, and
`I₁,I₃` injective resolutions of its endpoints. The canonical connecting
transformation on `S` equals the horseshoe boundary computed from
`I₁,I₃` in every degree `n`, as a special case of the equality for any
compatible horseshoe data. -/
theorem rightDerivedConnecting_eq_endpoints (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (F.rightDerivedConnecting n).app ⟨S, hS⟩ = RightDerivedDelta.RDdelta F n S hS I₁ I₃ :=
  canonicalConnecting_eq_horseshoe F n (HorseshoeData.ofEndpoints S hS I₁ I₃)

end CategoryTheory.Functor.RightDerived
