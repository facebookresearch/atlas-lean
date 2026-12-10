/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomDerivationEvaluation

/-!
# Affine coordinates and change of reference for actual base-relative maps

An actual reference map identifies its entire map space with native derivations
on the source base with restricted target coefficients. The universal ordinary
framed factor is an affine equivalence for the same derivation module. Reference
changes retain the genuine difference of the two maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ : CommAlgCat.{u} k}
  {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
  {f : S₁ ⟶ S₀}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁}
  {e₀ : FramedSquareZeroExtension S₀ M₀}

/-- Three actual base-relative differences satisfy the additive torsor cocycle identity. -/
theorem derivation_vsub_add (r s t : BaseHom f α e₁ e₀) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) + (s -ᵥ t) = r -ᵥ t :=
  RelativeHom.derivation_vsub_add (e₀.basePullbackFactorRelative f α r)
    (e₀.basePullbackFactorRelative f α s) (e₀.basePullbackFactorRelative f α t)

/-- Reversing the two actual maps negates their native derivation difference. -/
theorem derivation_vsub_reverse (r s : BaseHom f α e₁ e₀) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = -(s -ᵥ r) :=
  RelativeHom.derivation_vsub_reverse (e₀.basePullbackFactorRelative f α r)
    (e₀.basePullbackFactorRelative f α s)

/-- Changing the actual reference adds the difference of the two reference maps. -/
theorem derivationEquivOf_change (g h r : BaseHom f α e₁ e₀) :
    derivationEquivOf h r = derivationEquivOf g r + derivationEquivOf h g :=
  (derivation_vsub_add r g h).symm

/-- Native derivation coordinates retain an independently supplied translation. -/
theorem derivationEquivOf_vadd (g r : BaseHom f α e₁ e₀)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    derivationEquivOf g (d +ᵥ r) = d + derivationEquivOf g r := by
  change RelativeHom.derivationEquivOf (e₀.basePullbackFactorRelative f α g)
    (e₀.basePullbackFactorRelative f α (d +ᵥ r)) =
      d + RelativeHom.derivationEquivOf (e₀.basePullbackFactorRelative f α g)
        (e₀.basePullbackFactorRelative f α r)
  rw [basePullbackFactorRelative_derivation_vadd]
  exact RelativeHom.derivationEquivOf_vadd
    (e₀.basePullbackFactorRelative f α g) (e₀.basePullbackFactorRelative f α r) d

/-- Reconstructing coordinates after a reference change keeps the same actual base-relative map. -/
theorem derivationEquivOf_symm_change (g h : BaseHom f α e₁ e₀)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    (derivationEquivOf h).symm (d + derivationEquivOf h g) =
      (derivationEquivOf g).symm d := by
  apply (derivationEquivOf h).injective
  rw [Equiv.apply_symm_apply, derivationEquivOf_symm_apply,
    derivationEquivOf_vadd]

/-- The paired universal factor identifies base-relative and relative reference coordinates. -/
theorem derivationEquivOf_pullbackFactor (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf g r = RelativeHom.derivationEquivOf
      (e₀.basePullbackFactorRelative f α g) (e₀.basePullbackFactorRelative f α r) := rfl

/-- The two universal constructions identify base-relative coordinates with ordinary framed-map coordinates. -/
theorem derivationEquivOf_universalFramedHom (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf g r = Hom.derivationEquivOf
      (universalFramedHomEquiv f α e₁ e₀ g) (universalFramedHomEquiv f α e₁ e₀ r) := rfl

section Affine

variable [Nonempty (BaseHom f α e₁ e₀)]

/-- An actual reference is an affine coordinate equivalence over the source-base algebra. -/
def derivationAffineEquivOf (g : BaseHom f α e₁ e₀) :
    BaseHom f α e₁ e₀ ≃ᵃ[↥S₁]
      Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier :=
  (AffineEquiv.vaddConst ↥S₁ g).symm

/-- Affine coordinates retain the same actual vector difference as the set equivalence. -/
@[simp]
theorem derivationAffineEquivOf_apply (g r : BaseHom f α e₁ e₀) :
    derivationAffineEquivOf g r = (r -ᵥ g : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) := rfl

/-- Affine reconstruction translates the supplied actual reference map. -/
@[simp]
theorem derivationAffineEquivOf_symm_apply (g : BaseHom f α e₁ e₀)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    (derivationAffineEquivOf g).symm d = d +ᵥ g := rfl

/-- The native linear part of actual reference coordinates is identity. -/
@[simp]
theorem derivationAffineEquivOf_linear (g : BaseHom f α e₁ e₀) :
    (derivationAffineEquivOf g).linear = LinearEquiv.refl ↥S₁
      (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) := rfl

/-- The universal ordinary framed factor is affine for the same native derivation module. -/
def universalFramedAffineEquiv :
    letI : Nonempty (e₁.pushout α.hom ⟶ e₀.basePullback f) :=
      ⟨universalFramedHomEquiv f α e₁ e₀ (Classical.choice inferInstance)⟩
    BaseHom f α e₁ e₀ ≃ᵃ[↥S₁] (e₁.pushout α.hom ⟶ e₀.basePullback f) := by
  letI : Nonempty (e₁.pushout α.hom ⟶ e₀.basePullback f) :=
    ⟨universalFramedHomEquiv f α e₁ e₀ (Classical.choice inferInstance)⟩
  exact
    { toEquiv := universalFramedHomEquiv f α e₁ e₀
      linear := LinearEquiv.refl ↥S₁
        (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
      map_vadd' := by
        intro r d
        exact universalFramedHomEquiv_derivation_vadd d r }

/-- The affine universal comparison uses the actual coefficient-pushout and base-pullback factor. -/
@[simp]
theorem universalFramedAffineEquiv_apply (r : BaseHom f α e₁ e₀) :
    (universalFramedAffineEquiv (f := f) (α := α) (e₁ := e₁) (e₀ := e₀)).toEquiv r =
      universalFramedHomEquiv f α e₁ e₀ r := rfl

end Affine

end CommAlgCat.FramedSquareZeroExtension.BaseHom
