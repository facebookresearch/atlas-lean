/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomCoefficientNaturality

/-!
# Framed source and target transport of actual mixed-base maps

Framing-preserving maps in either extension variable act on actual base-relative
maps while retaining the specified base map and coefficient map. Both actions
preserve the native derivation vectors, and their actual two-variable square
commutes. No choice of extending-algebra splitting enters these constructions.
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
  {e₀ e₀' e₀'' : FramedSquareZeroExtension S₀ M₀}
  {e₁ e₁' e₁'' : FramedSquareZeroExtension S₁ M₁}

/-- Actual framed target postcomposition preserves the original restricted coefficient index. -/
def postcompHom (h : e₀ ⟶ e₀') (r : BaseHom f α e₁ e₀) : BaseHom f α e₁ e₀' :=
  e₀'.basePullbackOriginalMap f α
    ((e₀.basePullbackFactorRelative f α r).comp
      (RelativeHom.ofHom (basePullbackMap f h)))

/-- Its original-algebra value is literal target postcomposition. -/
@[simp]
theorem postcompHom_apply (h : e₀ ⟶ e₀') (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    (postcompHom h r).hom.hom x = h.hom.hom (r.hom.hom x) := rfl

/-- Actual framed source precomposition also preserves the original coefficient index. -/
def precompHom (h : e₁' ⟶ e₁) (r : BaseHom f α e₁ e₀) : BaseHom f α e₁' e₀ :=
  e₀.basePullbackOriginalMap f α
    ((RelativeHom.ofHom h).comp (e₀.basePullbackFactorRelative f α r))

/-- Its original-algebra value is literal source precomposition. -/
@[simp]
theorem precompHom_apply (h : e₁' ⟶ e₁) (r : BaseHom f α e₁ e₀) (x : ↥e₁'.E) :
    (precompHom h r).hom.hom x = r.hom.hom (h.hom.hom x) := rfl

/-- Framed target maps preserve each target coefficient's actual framing inclusion. -/
theorem framedMap_framingInclusion (h : e₀ ⟶ e₀') (m : M₀.carrier) :
    h.hom.hom (e₀.framingInclusion m) = e₀'.framingInclusion m :=
  (RelativeHom.ofHom h).map_kerIso_symm m

/-- Framed target transport preserves the full native derivation translation. -/
theorem postcompHom_derivation_vadd (h : e₀ ⟶ e₀')
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) : postcompHom h (d +ᵥ r) = d +ᵥ postcompHom h r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rw [postcompHom_apply, derivation_vadd_apply, map_add,
    framedMap_framingInclusion, derivation_vadd_apply, postcompHom_apply]

/-- Framed source transport preserves the same derivation on the source base. -/
theorem precompHom_derivation_vadd (h : e₁' ⟶ e₁)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) : precompHom h (d +ᵥ r) = d +ᵥ precompHom h r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rw [precompHom_apply, derivation_vadd_apply, (RelativeHom.ofHom h).map_proj,
    derivation_vadd_apply, precompHom_apply]

/-- Framed target transport preserves every actual vector difference. -/
theorem postcompHom_derivation_vsub (h : e₀ ⟶ e₀') (r s : BaseHom f α e₁ e₀) :
    (postcompHom h r -ᵥ postcompHom h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = r -ᵥ s := by
  have ht := postcompHom_derivation_vadd h
    (r -ᵥ s : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) s
  rw [derivation_vsub_vadd] at ht
  have hd := congrArg (fun t : BaseHom f α e₁ e₀' =>
    (t -ᵥ postcompHom h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)) ht
  simpa only [derivation_vadd_vsub] using hd

/-- Framed source transport preserves every actual vector difference. -/
theorem precompHom_derivation_vsub (h : e₁' ⟶ e₁) (r s : BaseHom f α e₁ e₀) :
    (precompHom h r -ᵥ precompHom h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = r -ᵥ s := by
  have ht := precompHom_derivation_vadd h
    (r -ᵥ s : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) s
  rw [derivation_vsub_vadd] at ht
  have hd := congrArg (fun t : BaseHom f α e₁' e₀ =>
    (t -ᵥ precompHom h s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)) ht
  simpa only [derivation_vadd_vsub] using hd

/-- The two actual framed transports commute without changing any map index. -/
theorem postcompHom_precompHom (h₁ : e₁' ⟶ e₁) (h₀ : e₀ ⟶ e₀')
    (r : BaseHom f α e₁ e₀) :
    postcompHom h₀ (precompHom h₁ r) = precompHom h₁ (postcompHom h₀ r) := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- Target transport composes according to actual categorical composition of framings. -/
theorem postcompHom_comp (h : e₀ ⟶ e₀') (i : e₀' ⟶ e₀'') (r : BaseHom f α e₁ e₀) :
    postcompHom i (postcompHom h r) = postcompHom (h ≫ i) r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- Source transport composes contravariantly according to actual framed source maps. -/
theorem precompHom_comp (h : e₁' ⟶ e₁) (i : e₁'' ⟶ e₁') (r : BaseHom f α e₁ e₀) :
    precompHom i (precompHom h r) = precompHom (i ≫ h) r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- Two-variable framed transport retains actual reference coordinates. -/
theorem derivationEquivOf_framedTransport (h₁ : e₁' ⟶ e₁) (h₀ : e₀ ⟶ e₀')
    (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf (postcompHom h₀ (precompHom h₁ g))
      (postcompHom h₀ (precompHom h₁ r)) = derivationEquivOf g r := by
  rw [derivationEquivOf_apply, postcompHom_derivation_vsub, precompHom_derivation_vsub]
  rfl

end CommAlgCat.FramedSquareZeroExtension.BaseHom
