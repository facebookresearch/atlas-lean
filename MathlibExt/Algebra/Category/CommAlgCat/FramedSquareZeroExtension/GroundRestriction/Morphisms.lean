/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Actual framed-map ascent through ground restriction

For an arbitrary ground-ring map R → k, an actual restricted framed map
ascends exactly when its extending-ring function commutes with the original
k-images. The original projection and framing squares are retained. This
criterion works without an original reference map. It complements the
native derivation-kernel coordinates available when a reference is supplied.

The actual native categorical automorphism ascends by the same condition on
its hom. Groupoid invertibility is earned by the original framed map API.
-/

@[expose] public noncomputable section

universe uR uk u

open CategoryTheory

namespace CommAlgCat.FramedSquareZeroExtension

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
  {e₁ e₂ e₃ : FramedSquareZeroExtension S M}

namespace Hom

/-- Ascend the actual restricted framed map when its original k-image square commutes. -/
def ascendGround (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f)
    (hc : ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c) :
    e₁ ⟶ e₂ where
  hom := CommAlgCat.ofHom
    { toRingHom := h.hom.hom.toRingHom
      commutes' := hc }
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact h.map_proj x
  frame := h.frame

/-- Actual ascent keeps every restricted extending-ring value. -/
@[simp]
theorem ascendGround_apply (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f)
    (hc : ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c)
    (x : ↥e₁.E) : (ascendGround f h hc).hom.hom x = h.hom.hom x := rfl

/-- Restricting the actual ascended map recovers the original smaller-ground map. -/
@[simp]
theorem restrictGround_ascendGround (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f)
    (hc : ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c) :
    (ascendGround f h hc).restrictGround f = h := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- An original map is recovered by the actual ascent of its restricted function. -/
@[simp]
theorem ascendGround_restrictGround (f : R →+* k) (h : e₁ ⟶ e₂) :
    ascendGround f (h.restrictGround f) (fun c => h.hom.hom.commutes c) = h := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- The original k-image square is the exact lift condition, with no reference-map premise. -/
theorem exists_restrictGround_eq_iff_algebraMap (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f) :
    (∃ j : e₁ ⟶ e₂, j.restrictGround f = h) ↔
      ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.hom.hom.commutes
  · intro hc
    exact ⟨ascendGround f h hc, restrictGround_ascendGround f h hc⟩

/-- The actual original lift is unique because restriction is faithful. -/
theorem ascendGround_unique (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f)
    (hc : ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c)
    (j : e₁ ⟶ e₂) (hj : j.restrictGround f = h) : j = ascendGround f h hc := by
  apply restrictGround_injective f
  exact hj.trans (restrictGround_ascendGround f h hc).symm

/-- Original k-image compatibility and actual ascent are stable under composition. -/
theorem ascendGround_comp (f : R →+* k)
    (h : e₁.restrictGround f ⟶ e₂.restrictGround f)
    (j : e₂.restrictGround f ⟶ e₃.restrictGround f)
    (hh : ∀ c : k, h.hom.hom (algebraMap k ↥e₁.E c) = algebraMap k ↥e₂.E c)
    (hj : ∀ c : k, j.hom.hom (algebraMap k ↥e₂.E c) = algebraMap k ↥e₃.E c) :
    ascendGround f (h ≫ j) (fun c => by
      change j.hom.hom (h.hom.hom (algebraMap k ↥e₁.E c)) = algebraMap k ↥e₃.E c
      rw [hh c, hj c]) = ascendGround f h hh ≫ ascendGround f j hj := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

end Hom

namespace Aut

variable {e : FramedSquareZeroExtension S M}

/-- Ascend an actual restricted native automorphism through its original k-image square. -/
def ascendGround (f : R →+* k) (a : CategoryTheory.Aut (e.restrictGround f))
    (ha : ∀ c : k, a.asIso.hom.hom.hom (algebraMap k ↥e.E c) = algebraMap k ↥e.E c) :
    CategoryTheory.Aut e :=
  CategoryTheory.Aut.of (CategoryTheory.asIso (Hom.ascendGround f a.asIso.hom ha))

/-- The original native automorphism hom is the actual ascended framed map. -/
@[simp]
theorem ascendGround_hom (f : R →+* k) (a : CategoryTheory.Aut (e.restrictGround f))
    (ha : ∀ c : k, a.asIso.hom.hom.hom (algebraMap k ↥e.E c) = algebraMap k ↥e.E c) :
    (ascendGround f a ha).asIso.hom = Hom.ascendGround f a.asIso.hom ha := rfl

/-- Native functorial automorphism restriction recovers the original restricted automorphism. -/
@[simp]
theorem mapAut_ascendGround (f : R →+* k) (a : CategoryTheory.Aut (e.restrictGround f))
    (ha : ∀ c : k, a.asIso.hom.hom.hom (algebraMap k ↥e.E c) = algebraMap k ↥e.E c) :
    (restrictGroundFunctor f S M).mapAut (ascendGround f a ha) = a := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.restrictGround_ascendGround f a.asIso.hom ha

/-- An actual automorphism lifts precisely when its hom commutes with the original k-images. -/
theorem exists_mapAut_eq_iff_algebraMap (f : R →+* k)
    (a : CategoryTheory.Aut (e.restrictGround f)) :
    (∃ b : CategoryTheory.Aut e, (restrictGroundFunctor f S M).mapAut b = a) ↔
      ∀ c : k, a.asIso.hom.hom.hom (algebraMap k ↥e.E c) = algebraMap k ↥e.E c := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.asIso.hom.hom.hom.commutes
  · intro ha
    exact ⟨ascendGround f a ha, mapAut_ascendGround f a ha⟩

end Aut

end CommAlgCat.FramedSquareZeroExtension
