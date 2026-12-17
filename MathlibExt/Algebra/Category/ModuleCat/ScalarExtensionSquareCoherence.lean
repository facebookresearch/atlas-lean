/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionSquareRightDerived

/-!
# Composition of coefficient-square comparisons

Three two-step factorizations of the same commutative ring map determine
coefficient-square isomorphisms between their scalar-extension functors.
The comparison from the first factorization to the third equals the two
successive comparisons. This follows from composition of restriction maps
and the native composition law for adjunction mates.

Ordinary right derivation preserves this transitivity and the original
degree-zero units. For the two-step exact-target readers, exactness is needed
only along the first and third factorizations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uS₀ uS₁ uS₂ uT v uC vC

namespace ModuleCat

variable {R : Type uR} [CommRing R] {S₀ : Type uS₀} [CommRing S₀]
  {S₁ : Type uS₁} [CommRing S₁] {S₂ : Type uS₂} [CommRing S₂]
  {T : Type uT} [CommRing T]
  (f₀ : R →+* S₀) (f₁ : R →+* S₁) (f₂ : R →+* S₂)
  (g₀ : S₀ →+* T) (g₁ : S₁ →+* T) (g₂ : S₂ →+* T)
  (h₀₁ : g₁.comp f₁ = g₀.comp f₀) (h₁₂ : g₂.comp f₂ = g₁.comp f₁)

local notation "MR" => ModuleCat.{max v uR uS₀ uS₁ uS₂ uT} R
local notation "MS₀" => ModuleCat.{max v uR uS₀ uS₁ uS₂ uT} S₀
local notation "MS₁" => ModuleCat.{max v uR uS₀ uS₁ uS₂ uT} S₁
local notation "MS₂" => ModuleCat.{max v uR uS₀ uS₁ uS₂ uT} S₂
local notation "MT" => ModuleCat.{max v uR uS₀ uS₁ uS₂ uT} T
local notation "L₀" => (extendScalars f₀ : MR ⥤ MS₀)
local notation "L₁" => (extendScalars f₁ : MR ⥤ MS₁)
local notation "L₂" => (extendScalars f₂ : MR ⥤ MS₂)
local notation "G₀" => (extendScalars g₀ : MS₀ ⥤ MT)
local notation "G₁" => (extendScalars g₁ : MS₁ ⥤ MT)
local notation "G₂" => (extendScalars g₂ : MS₂ ⥤ MT)
local notation "Q₀" => (restrictScalars f₀ : MS₀ ⥤ MR)
local notation "Q₁" => (restrictScalars f₁ : MS₁ ⥤ MR)
local notation "Q₂" => (restrictScalars f₂ : MS₂ ⥤ MR)
local notation "P₀" => (restrictScalars g₀ : MT ⥤ MS₀)
local notation "P₁" => (restrictScalars g₁ : MT ⥤ MS₁)
local notation "P₂" => (restrictScalars g₂ : MT ⥤ MS₂)
local notation "θ₀₁" => (extendScalarsSquareIso f₀ f₁ g₁ g₀ h₀₁ : L₀ ⋙ G₀ ≅ L₁ ⋙ G₁)
local notation "θ₁₂" => (extendScalarsSquareIso f₁ f₂ g₂ g₁ h₁₂ : L₁ ⋙ G₁ ≅ L₂ ⋙ G₂)
local notation "θ₀₂" =>
  (extendScalarsSquareIso f₀ f₂ g₂ g₀ (h₁₂.trans h₀₁) : L₀ ⋙ G₀ ≅ L₂ ⋙ G₂)
local notation "ρ₀₁" => (restrictScalarsSquareIso f₀ f₁ g₁ g₀ h₀₁ : P₁ ⋙ Q₁ ≅ P₀ ⋙ Q₀)
local notation "ρ₁₂" => (restrictScalarsSquareIso f₁ f₂ g₂ g₁ h₁₂ : P₂ ⋙ Q₂ ≅ P₁ ⋙ Q₁)
local notation "ρ₀₂" =>
  (restrictScalarsSquareIso f₀ f₂ g₂ g₀ (h₁₂.trans h₀₁) : P₂ ⋙ Q₂ ≅ P₀ ⋙ Q₀)
local notation "a₀" => ((extendRestrictScalarsAdj f₀).comp (extendRestrictScalarsAdj g₀) :
  (L₀ ⋙ G₀) ⊣ (P₀ ⋙ Q₀))
local notation "a₁" => ((extendRestrictScalarsAdj f₁).comp (extendRestrictScalarsAdj g₁) :
  (L₁ ⋙ G₁) ⊣ (P₁ ⋙ Q₁))
local notation "a₂" => ((extendRestrictScalarsAdj f₂).comp (extendRestrictScalarsAdj g₂) :
  (L₂ ⋙ G₂) ⊣ (P₂ ⋙ Q₂))

/-- The restriction comparison across three factorizations equals the two
successive restriction-square comparisons, in their contravariant order. -/
@[reassoc]
theorem restrictScalarsSquareIso_hom_trans : ρ₁₂.hom ≫ ρ₀₁.hom = ρ₀₂.hom := by
  ext N x
  rfl

/-- The canonical extension-square comparison from the first factorization
to the third is the composite through the middle factorization. -/
theorem extendScalarsSquareIso_trans : θ₀₁ ≪≫ θ₁₂ = θ₀₂ := by
  apply Iso.ext
  change θ₀₁.hom ≫ θ₁₂.hom = θ₀₂.hom
  have hm := conjugateEquiv_symm_comp a₂ a₁ a₀ ρ₁₂.hom ρ₀₁.hom
  rw [restrictScalarsSquareIso_hom_trans f₀ f₁ f₂ g₀ g₁ g₂ h₀₁ h₁₂] at hm
  exact hm

section DerivedCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- In every ordinary right-derived degree, the two coefficient-square maps
compose to the canonical map between the first and third factorizations. -/
@[reassoc]
theorem rightDerived_scalar_square_trans (F : C ⥤ MR) [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F θ₀₁.hom) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F θ₁₂.hom) n).app X =
      (NatTrans.rightDerived (whiskerLeft F θ₀₂.hom) n).app X := by
  have he := congrArg (fun e : (L₀ ⋙ G₀) ≅ (L₂ ⋙ G₂) => e.hom)
    (extendScalarsSquareIso_trans f₀ f₁ f₂ g₀ g₁ g₂ h₀₁ h₁₂)
  have hw : whiskerLeft F θ₀₁.hom ≫ whiskerLeft F θ₁₂.hom =
      whiskerLeft F θ₀₂.hom := by
    rw [← Functor.whiskerLeft_comp]
    exact congrArg (whiskerLeft F) he
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun α => (NatTrans.rightDerived α n).app X) hw

/-- The composite degree-zero coefficient map preserves the original
`toRightDerivedZero` maps at both endpoint factorizations. -/
@[reassoc]
theorem toRightDerivedZero_scalar_square_trans (F : C ⥤ MR) [F.Additive] (X : C) :
    (F ⋙ (L₀ ⋙ G₀)).toRightDerivedZero.app X ≫
        ((NatTrans.rightDerived (whiskerLeft F θ₀₁.hom) 0).app X ≫
          (NatTrans.rightDerived (whiskerLeft F θ₁₂.hom) 0).app X) =
      θ₀₂.hom.app (F.obj X) ≫ (F ⋙ (L₂ ⋙ G₂)).toRightDerivedZero.app X := by
  rw [rightDerived_scalar_square_trans f₀ f₁ f₂ g₀ g₁ g₂ h₀₁ h₁₂ F 0 X]
  exact toRightDerivedZero_scalar_square f₀ f₂ g₂ g₀ (h₁₂.trans h₀₁) F X

end DerivedCoefficients

section ExactEndpoints

variable [PreservesFiniteLimits L₀] [PreservesFiniteColimits L₀]
  [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- The two successive derived square maps intertwine the endpoint two-step
readers whenever the endpoint extensions are exact. -/
@[reassoc]
theorem rightDerived_scalar_square_trans_compare (F : C ⥤ MR) [F.Additive]
    (n : ℕ) (X : C) :
    ((NatTrans.rightDerived (whiskerLeft F θ₀₁.hom) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F θ₁₂.hom) n).app X) ≫
        ((F ⋙ L₂).rightDerivedCompIso G₂ n).hom.app X ≫
        G₂.map ((F.rightDerivedCompIso L₂ n).hom.app X) =
      ((F ⋙ L₀).rightDerivedCompIso G₀ n).hom.app X ≫
        G₀.map ((F.rightDerivedCompIso L₀ n).hom.app X) ≫
        θ₀₂.hom.app ((F.rightDerived n).obj X) := by
  rw [rightDerived_scalar_square_trans f₀ f₁ f₂ g₀ g₁ g₂ h₀₁ h₁₂ F n X]
  exact rightDerived_scalar_extension_square_compare f₀ f₂ g₂ g₀ (h₁₂.trans h₀₁) F n X

end ExactEndpoints

end ModuleCat
