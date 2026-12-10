/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Morphisms
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Derivations
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaseHom

/-!
# Ground restriction of mixed framed extension maps

Arbitrary coefficient-relative and base-relative extension maps restrict
through the actual algebra functor. The S-linear coefficient functions and
native base-restricted coefficient objects are retained, since the base-ring
functions themselves are unchanged. Original ground-image compatibility is
the exact ascent condition for both kinds of actual map.

For coefficient-relative maps, translation by a native derivation commutes
with this restriction, retaining the original literal image and framing.
-/

@[expose] public noncomputable section

universe uR uk u

open CategoryTheory
open scoped ModuleCat.Algebra CommAlgCat.FramedGroundScalars

namespace CommAlgCat.FramedSquareZeroExtension

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k]
  {S S' : CommAlgCat.{u} k} {M N : ModuleCat.{u} ↥S} {M' : ModuleCat.{u} ↥S'}

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}

/-- Restrict the actual coefficient-relative map without changing its S-linear coefficient map. -/
def restrictGround (f : R →+* k) (r : RelativeHom φ e₁ e₂) :
    RelativeHom φ (e₁.restrictGround f) (e₂.restrictGround f) where
  hom := (CommAlgCat.restrictScalars f).map r.hom
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact r.map_proj x
  frame := r.frame

/-- The actual original relative extending-ring value is retained. -/
@[simp]
theorem restrictGround_apply (f : R →+* k) (r : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    (r.restrictGround f).hom.hom x = r.hom.hom x := rfl

/-- The ground-restriction map is injective on actual coefficient-relative maps. -/
theorem restrictGround_injective (f : R →+* k) :
    Function.Injective (restrictGround (φ := φ) (e₁ := e₁) (e₂ := e₂) f) := by
  intro r s hrs
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun t : RelativeHom φ (e₁.restrictGround f) (e₂.restrictGround f) =>
    t.hom.hom x) hrs

/-- Ascend the actual relative map when its original k-images commute. -/
def ascendGround (f : R →+* k)
    (r : RelativeHom φ (e₁.restrictGround f) (e₂.restrictGround f))
    (hr : ∀ c : k, r.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c) :
    RelativeHom φ e₁ e₂ where
  hom := CommAlgCat.ofHom
    { toRingHom := r.hom.hom.toRingHom
      commutes' := hr }
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact r.map_proj x
  frame := r.frame

/-- Restriction of the actual relative ascent recovers the original map. -/
@[simp]
theorem restrictGround_ascendGround (f : R →+* k)
    (r : RelativeHom φ (e₁.restrictGround f) (e₂.restrictGround f))
    (hr : ∀ c : k, r.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c) :
    (ascendGround f r hr).restrictGround f = r := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- The original ground-image square is the exact lift criterion for actual relative maps. -/
theorem exists_restrictGround_eq_iff_algebraMap (f : R →+* k)
    (r : RelativeHom φ (e₁.restrictGround f) (e₂.restrictGround f)) :
    (∃ s : RelativeHom φ e₁ e₂, s.restrictGround f = r) ↔
      ∀ c : k, r.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c := by
  constructor
  · rintro ⟨s, rfl⟩
    exact s.hom.hom.commutes
  · intro hr
    exact ⟨ascendGround f r hr, restrictGround_ascendGround f r hr⟩

/-- Native derivation translation retains its actual relative map under ground restriction. -/
@[simp]
theorem restrictGround_derivation_vadd [Algebra R k]
    (d : Derivation k ↥S N.carrier) (r : RelativeHom φ e₁ e₂) :
    (d +ᵥ r).restrictGround (algebraMap R k) =
      restrictGroundDerivation (R := R) d +ᵥ r.restrictGround (algebraMap R k) := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rw [restrictGround_apply, derivation_vadd_apply, derivation_vadd_apply] <;> rfl

end RelativeHom

namespace BaseHom

variable {g : S' ⟶ S}
  {α : M' ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M}
  {e' : FramedSquareZeroExtension S' M'} {e : FramedSquareZeroExtension S M}

/-- Restrict an actual base-relative map with the native original coefficient restriction. -/
def restrictGround (f : R →+* k) (r : BaseHom g α e' e) :
    BaseHom ((CommAlgCat.restrictScalars f).map g) α
      (e'.restrictGround f) (e.restrictGround f) where
  hom := (CommAlgCat.restrictScalars f).map r.hom
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact r.map_proj x
  frame := r.frame

/-- The actual base-relative algebra function is unchanged. -/
@[simp]
theorem restrictGround_apply (f : R →+* k) (r : BaseHom g α e' e) (x : ↥e'.E) :
    (r.restrictGround f).hom.hom x = r.hom.hom x := rfl

/-- Original ground restriction is injective on actual base-relative maps. -/
theorem restrictGround_injective (f : R →+* k) :
    Function.Injective (restrictGround (g := g) (α := α) (e' := e') (e := e) f) := by
  intro r s hrs
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun t : BaseHom ((CommAlgCat.restrictScalars f).map g) α
    (e'.restrictGround f) (e.restrictGround f) => t.hom.hom x) hrs

/-- Ascend an actual base-relative map with its retained projection and coefficient squares. -/
def ascendGround (f : R →+* k)
    (r : BaseHom ((CommAlgCat.restrictScalars f).map g) α
      (e'.restrictGround f) (e.restrictGround f))
    (hr : ∀ c : k, r.hom.hom (algebraMap k ↥e'.E c) = algebraMap k ↥e.E c) :
    BaseHom g α e' e where
  hom := CommAlgCat.ofHom
    { toRingHom := r.hom.hom.toRingHom
      commutes' := hr }
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact r.map_proj x
  frame := r.frame

/-- The actual smaller-ground base-relative map is recovered by restriction after ascent. -/
@[simp]
theorem restrictGround_ascendGround (f : R →+* k)
    (r : BaseHom ((CommAlgCat.restrictScalars f).map g) α
      (e'.restrictGround f) (e.restrictGround f))
    (hr : ∀ c : k, r.hom.hom (algebraMap k ↥e'.E c) = algebraMap k ↥e.E c) :
    (ascendGround f r hr).restrictGround f = r := by
  apply BaseHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- The original ground-image square is the exact lift condition for actual base-relative maps. -/
theorem exists_restrictGround_eq_iff_algebraMap (f : R →+* k)
    (r : BaseHom ((CommAlgCat.restrictScalars f).map g) α
      (e'.restrictGround f) (e.restrictGround f)) :
    (∃ s : BaseHom g α e' e, s.restrictGround f = r) ↔
      ∀ c : k, r.hom.hom (algebraMap k ↥e'.E c) = algebraMap k ↥e.E c := by
  constructor
  · rintro ⟨s, rfl⟩
    exact s.hom.hom.commutes
  · intro hr
    exact ⟨ascendGround f r hr, restrictGround_ascendGround f r hr⟩

end BaseHom

end CommAlgCat.FramedSquareZeroExtension
