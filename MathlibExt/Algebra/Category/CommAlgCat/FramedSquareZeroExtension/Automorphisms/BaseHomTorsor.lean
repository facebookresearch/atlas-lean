/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomUniversalMaps
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsor

/-!
# Derivation torsors of actual maps changing base and coefficients

The paired pullback factor identifies `BaseHom f α e₁ e₀` with relative maps
into `e₀.basePullback f`. Its existing native derivation action and difference
therefore give an action on actual base-relative maps. The derivations have
domain the source base and coefficients in the exact restriction of the target
module. Neither the base map nor the coefficient map is required to be invertible.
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

/-- Translate an actual base-relative map through its literal paired pullback factor. -/
instance derivationVAdd :
    VAdd (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
      (BaseHom f α e₁ e₀) where
  vadd d r := e₀.basePullbackOriginalMap f α
    (d +ᵥ e₀.basePullbackFactorRelative f α r)

/-- Base-relative vector differences are the existing relative differences of paired factors. -/
instance derivationVSub :
    VSub (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
      (BaseHom f α e₁ e₀) where
  vsub r s := e₀.basePullbackFactorRelative f α r -ᵥ
    e₀.basePullbackFactorRelative f α s

/-- The action is the existing pullback factor action followed by first projection. -/
theorem derivation_vadd_eq
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) :
    d +ᵥ r = e₀.basePullbackOriginalMap f α
      (d +ᵥ e₀.basePullbackFactorRelative f α r) := rfl

/-- The vector difference retains both actual paired pullback factors. -/
theorem derivation_vsub_eq (r s : BaseHom f α e₁ e₀) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) =
        e₀.basePullbackFactorRelative f α r -ᵥ e₀.basePullbackFactorRelative f α s := rfl

/-- The actual paired factor preserves translations without changing the coefficient restriction. -/
@[simp]
theorem basePullbackFactorRelative_derivation_vadd
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) :
    e₀.basePullbackFactorRelative f α (d +ᵥ r) =
      d +ᵥ e₀.basePullbackFactorRelative f α r :=
  e₀.basePullbackFactorRelative_original f α _

/-- First projection of the relative universal equivalence preserves translations. -/
@[simp]
theorem basePullbackOriginalMap_derivation_vadd
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : RelativeHom α.hom e₁ (e₀.basePullback f)) :
    e₀.basePullbackOriginalMap f α (d +ᵥ r) =
      d +ᵥ e₀.basePullbackOriginalMap f α r := by
  apply (e₀.basePullbackRelativeHomEquiv f α e₁).symm.injective
  change e₀.basePullbackFactorRelative f α (e₀.basePullbackOriginalMap f α (d +ᵥ r)) =
    e₀.basePullbackFactorRelative f α (d +ᵥ e₀.basePullbackOriginalMap f α r)
  rw [e₀.basePullbackFactorRelative_original, basePullbackFactorRelative_derivation_vadd,
    e₀.basePullbackFactorRelative_original]

/-- A map is recovered by translating any reference by their actual vector difference. -/
@[simp]
theorem derivation_vsub_vadd (r s : BaseHom f α e₁ e₀) :
    (r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) +ᵥ s = r := by
  apply (e₀.basePullbackRelativeHomEquiv f α e₁).symm.injective
  change e₀.basePullbackFactorRelative f α
    ((r -ᵥ s : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) +ᵥ s) =
        e₀.basePullbackFactorRelative f α r
  rw [basePullbackFactorRelative_derivation_vadd]
  exact RelativeHom.derivation_vsub_vadd
    (e₀.basePullbackFactorRelative f α r) (e₀.basePullbackFactorRelative f α s)

/-- Subtracting a reference from its translation recovers the exact native derivation. -/
@[simp]
theorem derivation_vadd_vsub
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) : (d +ᵥ r) -ᵥ r = d := by
  change (e₀.basePullbackFactorRelative f α (d +ᵥ r) -ᵥ
    e₀.basePullbackFactorRelative f α r : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) = d
  rw [basePullbackFactorRelative_derivation_vadd]
  exact RelativeHom.derivation_vadd_vsub d (e₀.basePullbackFactorRelative f α r)

/-- Actual base-relative maps carry the additive action of source-base derivations. -/
instance derivationAddAction :
    AddAction (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
      (BaseHom f α e₁ e₀) where
  vadd d r := e₀.basePullbackOriginalMap f α
    (d +ᵥ e₀.basePullbackFactorRelative f α r)
  zero_vadd r := by
    apply (e₀.basePullbackRelativeHomEquiv f α e₁).symm.injective
    change e₀.basePullbackFactorRelative f α
      ((0 : Derivation k ↥S₁
        ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) +ᵥ r) =
          e₀.basePullbackFactorRelative f α r
    rw [basePullbackFactorRelative_derivation_vadd, zero_vadd]
  add_vadd d₁ d₂ r := by
    apply (e₀.basePullbackRelativeHomEquiv f α e₁).symm.injective
    change e₀.basePullbackFactorRelative f α ((d₁ + d₂) +ᵥ r) =
      e₀.basePullbackFactorRelative f α (d₁ +ᵥ (d₂ +ᵥ r))
    rw [basePullbackFactorRelative_derivation_vadd, basePullbackFactorRelative_derivation_vadd,
      basePullbackFactorRelative_derivation_vadd, add_vadd]

/-- Whenever an actual base-relative map exists, the complete map space is a native additive torsor. -/
instance derivationAddTorsor [Nonempty (BaseHom f α e₁ e₀)] :
    AddTorsor (Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
      (BaseHom f α e₁ e₀) where
  toAddAction := inferInstance
  vsub r s := e₀.basePullbackFactorRelative f α r -ᵥ
    e₀.basePullbackFactorRelative f α s
  nonempty := inferInstance
  vsub_vadd' := derivation_vsub_vadd
  vadd_vsub' := derivation_vadd_vsub

/-- The framed universal factor also preserves the exact derivation action. -/
@[simp]
theorem universalFramedHomEquiv_derivation_vadd
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)
    (r : BaseHom f α e₁ e₀) :
    universalFramedHomEquiv f α e₁ e₀ (d +ᵥ r) =
      d +ᵥ universalFramedHomEquiv f α e₁ e₀ r := by
  change e₁.pushoutDesc α.hom (e₀.basePullbackFactorRelative f α (d +ᵥ r)) =
    d +ᵥ e₁.pushoutDesc α.hom (e₀.basePullbackFactorRelative f α r)
  rw [basePullbackFactorRelative_derivation_vadd, RelativeHom.pushoutDesc_derivation_vadd]

/-- Any actual base-relative reference gives coordinates in the native target-restricted derivations. -/
def derivationEquivOf (g : BaseHom f α e₁ e₀) :
    BaseHom f α e₁ e₀ ≃
      Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier := by
  letI : Nonempty (BaseHom f α e₁ e₀) := ⟨g⟩
  exact (Equiv.vaddConst g).symm

/-- Coordinates are the actual paired-factor vector difference. -/
@[simp]
theorem derivationEquivOf_apply (g r : BaseHom f α e₁ e₀) :
    derivationEquivOf g r = (r -ᵥ g : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) := rfl

/-- Reconstruction adds the supplied derivation to the actual reference map. -/
@[simp]
theorem derivationEquivOf_symm_apply (g : BaseHom f α e₁ e₀)
    (d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier) :
    (derivationEquivOf g).symm d = d +ᵥ g := rfl

/-- Every actual base-relative map is a unique native derivation translate of any reference. -/
theorem existsUnique_derivation_vadd (r g : BaseHom f α e₁ e₀) :
    ∃! d : Derivation k ↥S₁ ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier,
      d +ᵥ g = r := by
  refine ⟨r -ᵥ g, derivation_vsub_vadd r g, ?_⟩
  intro d hd
  have h := congrArg (fun r : BaseHom f α e₁ e₀ =>
    (r -ᵥ g : Derivation k ↥S₁
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M₀).carrier)) hd
  rw [derivation_vadd_vsub] at h
  exact h

end CommAlgCat.FramedSquareZeroExtension.BaseHom
