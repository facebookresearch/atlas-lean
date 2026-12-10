/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomAffineCoordinates

/-!
# Identity-base comparison with the existing relative-map torsor

The native identity restriction isomorphism identifies the derivation coefficients.
Under this actual comparison, the existing equivalence from identity-base maps to
relative maps respects translations, differences, reference coordinates and affine
structures. This retains the original coefficient-relative map type and action.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}
  {α : M ⟶ (ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N}
  {a : FramedSquareZeroExtension S M} {b : FramedSquareZeroExtension S N}

/-- The native identity restriction comparison gives a genuine linear derivation equivalence. -/
def identityBaseDerivationEquiv (N : ModuleCat.{u} ↥S) :
    Derivation k ↥S ((ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N).carrier
      ≃ₗ[↥S] Derivation k ↥S N.carrier :=
  (basePullbackIdentityCoefficient N).toLinearEquiv.compDer

/-- The identity coefficient comparison retains each literal derivation value. -/
@[simp]
theorem identityBaseDerivationEquiv_apply
    (d : Derivation k ↥S
      ((ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N).carrier) (s : ↥S) :
    identityBaseDerivationEquiv N d s = (show N.carrier from d s) := rfl

/-- The existing identity-base map equivalence carries translations by the native coefficient comparison. -/
theorem toRelativeHom_derivation_vadd
    (d : Derivation k ↥S
      ((ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N).carrier)
    (r : BaseHom (𝟙 S) α a b) :
    toRelativeHom (d +ᵥ r) = identityBaseDerivationEquiv N d +ᵥ toRelativeHom r := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (d +ᵥ r).hom.hom x =
    (identityBaseDerivationEquiv N d +ᵥ toRelativeHom r).hom.hom x
  rw [derivation_vadd_apply, RelativeHom.derivation_vadd_apply]
  rfl

/-- The same native comparison carries the actual difference of two identity-base maps. -/
theorem toRelativeHom_derivation_vsub (r s : BaseHom (𝟙 S) α a b) :
    identityBaseDerivationEquiv N
      (r -ᵥ s : Derivation k ↥S
        ((ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N).carrier) =
          (toRelativeHom r -ᵥ toRelativeHom s : Derivation k ↥S N.carrier) := by
  apply Derivation.ext
  intro t
  obtain ⟨x, hx⟩ := a.proj_surj t
  rw [← hx]
  change (show N.carrier from
    (r -ᵥ s : Derivation k ↥S
      ((ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj N).carrier)
        (a.proj.hom x)) = _
  rw [derivation_vsub_apply_proj, RelativeHom.derivation_vsub_apply_proj]
  apply congrArg b.kerIso
  apply Subtype.ext
  rfl

/-- Actual identity-base reference coordinates recover the previous relative reference coordinates. -/
theorem derivationEquivOf_toRelativeHom (g r : BaseHom (𝟙 S) α a b) :
    identityBaseDerivationEquiv N (derivationEquivOf g r) =
      RelativeHom.derivationEquivOf (toRelativeHom g) (toRelativeHom r) :=
  toRelativeHom_derivation_vsub r g

section Affine

variable [Nonempty (BaseHom (𝟙 S) α a b)]

/-- The identity-base bridge is a native affine equivalence with the established relative-map torsor. -/
def identityBaseRelativeAffineEquiv :
    letI : Nonempty (RelativeHom (relativeCoefficient α) a b) :=
      ⟨toRelativeHom (Classical.choice (inferInstance : Nonempty (BaseHom (𝟙 S) α a b)))⟩
    BaseHom (𝟙 S) α a b ≃ᵃ[↥S] RelativeHom (relativeCoefficient α) a b := by
  letI : Nonempty (RelativeHom (relativeCoefficient α) a b) :=
    ⟨toRelativeHom (Classical.choice (inferInstance : Nonempty (BaseHom (𝟙 S) α a b)))⟩
  exact
    { toEquiv := equivRelativeHom α a b
      linear := identityBaseDerivationEquiv N
      map_vadd' := by
        intro r d
        exact toRelativeHom_derivation_vadd d r }

/-- Its map is the existing framed coefficient-relative bridge. -/
@[simp]
theorem identityBaseRelativeAffineEquiv_apply (r : BaseHom (𝟙 S) α a b) :
    (identityBaseRelativeAffineEquiv (α := α) (a := a) (b := b)).toEquiv r =
      toRelativeHom r := rfl

/-- Its actual linear part is the native identity coefficient-restriction isomorphism on derivations. -/
@[simp]
theorem identityBaseRelativeAffineEquiv_linear :
    (identityBaseRelativeAffineEquiv (α := α) (a := a) (b := b)).linear =
      identityBaseDerivationEquiv N := rfl

end Affine

end CommAlgCat.FramedSquareZeroExtension.BaseHom
