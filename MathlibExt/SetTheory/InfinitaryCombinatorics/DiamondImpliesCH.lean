/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Cardinal.ContinuumHypothesis
public import MathlibExt.SetTheory.InfinitaryCombinatorics.Diamond

/-!
# The diamond principle implies the continuum hypothesis

Assuming diamond at `ℵ₁`, restrict the guesses to `ω`. Stationarity lets us pick a correct
guess at or above `ω` for every subset of `ω`. This gives the upper bound on the continuum;
Cantor's theorem supplies the lower bound through the existing CH characterization.

## References

* J. Donald Monk, [*Notes on Set Theory*](https://euclid.colorado.edu/~monkd/full.pdf),
  University of Colorado Boulder, July 22, 2024, Chapter 23, Theorem 23.13.
-/

public section

open Cardinal Ordinal Set

namespace MetaMathlibExt

/-- **Diamond implies the continuum hypothesis.** In any universe, if the diamond principle
holds at `ℵ₁` (every subset of `ω₁` is guessed stationarily often), then `2 ^ ℵ₀ = ℵ₁`.
See J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Theorem 23.13. -/
theorem diamond_aleph_one_implies_continuumHypothesis.{u} :
    Diamond (ℵ₁ : Cardinal.{u}) → ContinuumHypothesis.{u} := by
  intro h
  obtain ⟨S, -, hS⟩ := h
  have hω : (ω : Ordinal.{u}) < (ℵ₁ : Cardinal.{u}).ord := by
    rw [← ord_aleph0, ord_lt_ord]
    exact aleph0_lt_aleph_one
  let incl : Iio (ω : Ordinal.{u}) → Iio (ℵ₁ : Cardinal.{u}).ord :=
    fun x => ⟨x, x.property.trans hω⟩
  let restrict (α : Iio (ℵ₁ : Cardinal.{u}).ord) : Set (Iio (ω : Ordinal.{u})) :=
    Subtype.val ⁻¹' S α
  have hsurj : Function.Surjective restrict := by
    intro Y
    obtain ⟨α, hguess, hle⟩ := (hS (incl '' Y)).isCofinal ⟨ω, hω⟩
    have hωα : (ω : Ordinal.{u}) ≤ (α : Ordinal.{u}) := hle
    refine ⟨α, Set.ext fun x => ?_⟩
    change (x : Ordinal.{u}) ∈ S α ↔ x ∈ Y
    rw [← show (Subtype.val '' (incl '' Y)) ∩ Iio (α : Ordinal.{u}) = S α from hguess]
    constructor
    · rintro ⟨⟨_, ⟨y, hy, rfl⟩, hval⟩, _⟩
      have hyx : y = x := Subtype.ext hval
      exact hyx ▸ hy
    · intro hx
      exact ⟨⟨incl x, ⟨x, hx, rfl⟩, rfl⟩, x.property.trans_le hωα⟩
  apply continuumHypothesis_iff_continuum_le_aleph_one.mpr
  simpa only [mk_set, cardinalMk_Iio, card_omega0, card_ord, ← lift_two_power, two_power_aleph0,
    Cardinal.lift_le] using mk_le_of_surjective hsurj

end MetaMathlibExt
