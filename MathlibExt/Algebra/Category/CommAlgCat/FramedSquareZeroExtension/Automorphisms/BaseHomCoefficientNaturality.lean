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
# Coefficient naturality of actual base-relative map torsors

An arbitrary target coefficient-relative map postcomposes actual base-relative
maps, with the coefficient map first restricted through the base map. An
arbitrary source coefficient-relative map precomposes them. These operations
retain literal extending-algebra maps and carry derivation coordinates by the
native coefficient transport. The two operations commute on actual algebra maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k] {S₀ S₁ : CommAlgCat.{u} k}
  {M₀ N₀ : ModuleCat.{u} ↥S₀} {M₁ N₁ : ModuleCat.{u} ↥S₁}
  {f : S₁ ⟶ S₀}
  {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
  {φ : M₀.carrier →ₗ[↥S₀] N₀.carrier} {ψ : N₁.carrier →ₗ[↥S₁] M₁.carrier}
  {e₀ : FramedSquareZeroExtension S₀ M₀} {e₀' : FramedSquareZeroExtension S₀ N₀}
  {e₁ : FramedSquareZeroExtension S₁ M₁} {e₁' : FramedSquareZeroExtension S₁ N₁}

/-- Restrict the arbitrary second coefficient map before composing it with the first. -/
def relativePostCoefficient (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀)
    (φ : M₀.carrier →ₗ[↥S₀] N₀.carrier) :
    M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj N₀ :=
  α ≫ (ModuleCat.restrictScalars f.hom.toRingHom).map
    (ModuleCat.ofHom (X := M₀) (Y := N₀) φ)

/-- Target coefficient transport is the native restricted linear-map composition on derivations. -/
def relativePostDerivation (f : S₁ ⟶ S₀) (φ : M₀.carrier →ₗ[↥S₀] N₀.carrier) :
    Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier →ₗ[↥S₁]
      Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj N₀).carrier :=
  ((ModuleCat.restrictScalars f.hom.toRingHom).map
    (ModuleCat.ofHom (X := M₀) (Y := N₀) φ)).hom.compDer

/-- Its coefficient values are exactly the original coefficient map. -/
@[simp]
theorem relativePostDerivation_apply
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (s : ↥S₁) : relativePostDerivation f φ d s =
      (show ((ModuleCat.restrictScalars f.hom.toRingHom).obj N₀).carrier from
        φ (show M₀.carrier from d s)) := rfl

/-- Postcompose an actual base-relative map through the native relative pullback map. -/
def postcompRelative (h : RelativeHom φ e₀ e₀') (r : BaseHom f α e₁ e₀) :
    BaseHom f (relativePostCoefficient f α φ) e₁ e₀' :=
  e₀'.basePullbackOriginalMap f (relativePostCoefficient f α φ)
    ((e₀.basePullbackFactorRelative f α r).comp (basePullbackMapRelative f h))

/-- The resulting algebra value is literal target postcomposition. -/
@[simp]
theorem postcompRelative_apply (h : RelativeHom φ e₀ e₀') (r : BaseHom f α e₁ e₀)
    (x : ↥e₁.E) : (postcompRelative h r).hom.hom x = h.hom.hom (r.hom.hom x) := rfl

/-- The target coefficient map transports every actual derivation translation. -/
theorem postcompRelative_derivation_vadd (h : RelativeHom φ e₀ e₀')
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) :
    postcompRelative h (d +ᵥ r) = relativePostDerivation f φ d +ᵥ postcompRelative h r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rw [postcompRelative_apply, derivation_vadd_apply, map_add,
    RelativeHom.map_framingInclusion, derivation_vadd_apply, postcompRelative_apply]
  rfl

/-- Actual target postcomposition transports all vector differences by the restricted coefficient map. -/
theorem postcompRelative_derivation_vsub (h : RelativeHom φ e₀ e₀')
    (r s : BaseHom f α e₁ e₀) :
    (postcompRelative h r -ᵥ postcompRelative h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj N₀).carrier) =
        relativePostDerivation f φ (r -ᵥ s) := by
  have hm := postcompRelative_derivation_vadd h
    (r -ᵥ s : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) s
  rw [derivation_vsub_vadd] at hm
  have hv := congrArg (fun t : BaseHom f (relativePostCoefficient f α φ) e₁ e₀' =>
    (t -ᵥ postcompRelative h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj N₀).carrier)) hm
  simpa only [derivation_vadd_vsub] using hv

/-- Target postcomposition carries actual reference coordinates by the same native linear map. -/
theorem derivationEquivOf_postcompRelative (h : RelativeHom φ e₀ e₀')
    (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf (postcompRelative h g) (postcompRelative h r) =
      relativePostDerivation f φ (derivationEquivOf g r) :=
  postcompRelative_derivation_vsub h r g

/-- Compose an arbitrary source coefficient map with the specified restricted target coefficient map. -/
def relativePreCoefficient
    (ψ : N₁.carrier →ₗ[↥S₁] M₁.carrier)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    N₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀ :=
  ModuleCat.ofHom (X := N₁) (Y := M₁) ψ ≫ α

/-- Precompose through the existing coefficient-relative map and paired pullback factor. -/
def precompRelative (h : RelativeHom ψ e₁' e₁) (r : BaseHom f α e₁ e₀) :
    BaseHom f (relativePreCoefficient ψ α) e₁' e₀ :=
  e₀.basePullbackOriginalMap f (relativePreCoefficient ψ α)
    (h.comp (e₀.basePullbackFactorRelative f α r))

/-- The algebra value is literal precomposition through the source map. -/
@[simp]
theorem precompRelative_apply (h : RelativeHom ψ e₁' e₁) (r : BaseHom f α e₁ e₀)
    (x : ↥e₁'.E) : (precompRelative h r).hom.hom x = r.hom.hom (h.hom.hom x) := rfl

/-- Source coefficient-relative precomposition retains every target-valued derivation translation. -/
theorem precompRelative_derivation_vadd (h : RelativeHom ψ e₁' e₁)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) : precompRelative h (d +ᵥ r) = d +ᵥ precompRelative h r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rw [precompRelative_apply, derivation_vadd_apply, h.map_proj,
    derivation_vadd_apply, precompRelative_apply]

/-- Source coefficient-relative precomposition retains actual vector differences. -/
theorem precompRelative_derivation_vsub (h : RelativeHom ψ e₁' e₁)
    (r s : BaseHom f α e₁ e₀) :
    (precompRelative h r -ᵥ precompRelative h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = r -ᵥ s := by
  have hm := precompRelative_derivation_vadd h
    (r -ᵥ s : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) s
  rw [derivation_vsub_vadd] at hm
  have hv := congrArg (fun t : BaseHom f (relativePreCoefficient ψ α) e₁' e₀ =>
    (t -ᵥ precompRelative h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)) hm
  simpa only [derivation_vadd_vsub] using hv

/-- Source precomposition retains the coordinates relative to the actual transported reference. -/
theorem derivationEquivOf_precompRelative (h : RelativeHom ψ e₁' e₁)
    (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf (precompRelative h g) (precompRelative h r) = derivationEquivOf g r :=
  precompRelative_derivation_vsub h r g

/-- The two coefficient transports commute on the actual extending-algebra maps. -/
theorem precompRelative_postcompRelative_hom
    (a : RelativeHom ψ e₁' e₁) (b : RelativeHom φ e₀ e₀') (r : BaseHom f α e₁ e₀) :
    (precompRelative a (postcompRelative b r)).hom =
      (postcompRelative b (precompRelative a r)).hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

section AffineTarget

variable [Nonempty (BaseHom f α e₁ e₀)]

/-- An arbitrary target coefficient-relative map acts affinely on the actual base-relative map torsor. -/
def postcompRelativeAffineMap (h : RelativeHom φ e₀ e₀') :
    letI : Nonempty (BaseHom f (relativePostCoefficient f α φ) e₁ e₀') :=
      ⟨postcompRelative h (Classical.choice inferInstance)⟩
    BaseHom f α e₁ e₀ →ᵃ[↥S₁] BaseHom f (relativePostCoefficient f α φ) e₁ e₀' := by
  letI : Nonempty (BaseHom f (relativePostCoefficient f α φ) e₁ e₀') :=
    ⟨postcompRelative h (Classical.choice inferInstance)⟩
  exact
    { toFun := postcompRelative h
      linear := relativePostDerivation f φ
      map_vadd' := by
        intro r d
        exact postcompRelative_derivation_vadd h d r }

/-- The affine target transport retains the actual algebra postcomposition. -/
@[simp]
theorem postcompRelativeAffineMap_apply (h : RelativeHom φ e₀ e₀') (r : BaseHom f α e₁ e₀) :
    (postcompRelativeAffineMap h).toFun r = postcompRelative h r := rfl

/-- Its native linear part is the restricted coefficient composition on derivations. -/
@[simp]
theorem postcompRelativeAffineMap_linear (h : RelativeHom φ e₀ e₀') :
    (postcompRelativeAffineMap h).linear = relativePostDerivation f φ := rfl

end AffineTarget

end CommAlgCat.FramedSquareZeroExtension.BaseHom
