/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.LinearEmbedding
import Mathlib.Data.ZMod.Defs

open Cslib.Complexity.CSP

namespace CSLibExtTest.LinearEmbedding

/-! Triples of bits that are not all equal. -/

private def nae : Set (Bool × Bool × Bool) := {t | ¬(t.1 = t.2.1 ∧ t.2.1 = t.2.2)}

-- Not-all-equal is semirich: the negation of the second given bit completes every pair.
example : IsSemirich nae := by
  refine ⟨fun x _ y _ ↦ ⟨!y, ?_⟩, fun x _ z _ ↦ ⟨!z, ?_⟩⟩ <;> simp [nae]

private def xs (b : Bool) : Prod.fst '' nae := ⟨b, (b, b, !b), by simp [nae], rfl⟩

private def ys (b : Bool) : (fun t : Bool × Bool × Bool ↦ t.2.1) '' nae :=
  ⟨b, (b, b, !b), by simp [nae], rfl⟩

private def zs (b : Bool) : (fun t : Bool × Bool × Bool ↦ t.2.2) '' nae :=
  ⟨b, (!b, b, b), by simp [nae], rfl⟩

-- Not-all-equal admits no linear embedding: two of its triples that differ in a single
-- coordinate force the map on that coordinate to take equal values on both bits.
example : ¬AdmitsLinearEmbedding nae := by
  rintro ⟨G, _, σ, φ, γ, hnc, h⟩
  have hσ : σ (xs false) = σ (xs true) :=
    add_right_cancel (add_right_cancel ((h (xs false) (ys false) (zs true) (by simp [nae, xs, ys,
      zs])).trans (h (xs true) (ys false) (zs true) (by simp [nae, xs, ys, zs])).symm))
  have hφ : φ (ys false) = φ (ys true) :=
    add_left_cancel (add_right_cancel ((h (xs false) (ys false) (zs true) (by simp [nae, xs, ys,
      zs])).trans (h (xs false) (ys true) (zs true) (by simp [nae, xs, ys, zs])).symm))
  have hγ : γ (zs false) = γ (zs true) :=
    add_left_cancel ((h (xs true) (ys false) (zs false) (by simp [nae, xs, ys, zs])).trans
      (h (xs true) (ys false) (zs true) (by simp [nae, xs, ys, zs])).symm)
  have cσ : ∀ x, σ x = σ (xs false) := by
    rintro ⟨_ | _, _⟩
    · rfl
    · exact hσ.symm
  have cφ : ∀ y, φ y = φ (ys false) := by
    rintro ⟨_ | _, _⟩
    · rfl
    · exact hφ.symm
  have cγ : ∀ z, γ z = γ (zs false) := by
    rintro ⟨_ | _, _⟩
    · rfl
    · exact hγ.symm
  rcases hnc with ⟨x, x', hne⟩ | ⟨y, y', hne⟩ | ⟨z, z', hne⟩
  · exact hne ((cσ x).trans (cσ x').symm)
  · exact hne ((cφ y).trans (cφ y').symm)
  · exact hne ((cγ z).trans (cγ z').symm)

/-! Triples of `ZMod 2` that sum to zero. -/

private def xor3 : Set (ZMod 2 × ZMod 2 × ZMod 2) := {t | t.1 + t.2.1 + t.2.2 = 0}

private theorem add_add_add_self (a b : ZMod 2) : a + b + (a + b) = 0 := by
  revert a b
  decide

private theorem add_add_add_self' (a b : ZMod 2) : a + (a + b) + b = 0 := by
  revert a b
  decide

-- XOR is semirich: the sum of the two given coordinates completes every pair.
example : IsSemirich xor3 :=
  ⟨fun x _ y _ ↦ ⟨x + y, add_add_add_self x y⟩, fun x _ z _ ↦ ⟨x + z, add_add_add_self' x z⟩⟩

-- XOR admits a linear embedding: the three inclusions into `ZMod 2`, the first non-constant.
example : AdmitsLinearEmbedding xor3 :=
  ⟨ZMod 2, inferInstance, Subtype.val, Subtype.val, Subtype.val,
    Or.inl ⟨⟨0, (0, 0, 0), show (0 : ZMod 2) + 0 + 0 = 0 by decide, rfl⟩,
      ⟨1, (1, 1, 0), show (1 : ZMod 2) + 1 + 0 = 0 by decide, rfl⟩, by decide⟩,
    fun _ _ _ h ↦ h⟩

/-! Triples of equal bits. -/

private def allEqual : Set (Bool × Bool × Bool) := {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}

-- The first coordinate `false` and the second coordinate `true` extend to no triple of equal
-- bits, although each occurs in one; so this set is not semirich.
example : ¬IsSemirich allEqual := by
  rintro ⟨h, -⟩
  obtain ⟨z, hz⟩ := h false ⟨(false, false, false), by simp [allEqual], rfl⟩ true
    ⟨(true, true, true), by simp [allEqual], rfl⟩
  simp [allEqual] at hz

end CSLibExtTest.LinearEmbedding
