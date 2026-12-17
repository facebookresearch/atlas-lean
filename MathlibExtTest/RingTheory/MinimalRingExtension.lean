/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MinimalRingExtension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Lemmas

/-! # Tests for minimal ring extensions -/

namespace MathlibExtTest.RingTheory.MinimalRingExtension

open Subring

-- The whole ring is no minimal extension of itself.
example {S : Type*} [CommRing S] : ¬ (⊤ : Subring S).IsMinimalRingExtension :=
  fun h => h.ne_top rfl

/-! ### The real numbers inside the complex numbers -/

-- `ℝ ⊂ ℂ` is a minimal ring extension: a ring between them that contains a non-real number `z`
-- contains `i = (z - Re z) / Im z`, hence every `a + b i`.
example : Complex.ofRealHom.range.IsMinimalRingExtension := by
  rw [isMinimalRingExtension_iff]
  refine ⟨fun h => ?_, fun T hRT => ?_⟩
  · obtain ⟨r, hr⟩ := RingHom.mem_range.1 (h ▸ Subring.mem_top Complex.I)
    have := congrArg Complex.im hr
    simp at this
  · by_cases hT : T ≤ Complex.ofRealHom.range
    · exact Or.inl (le_antisymm hT hRT)
    · right
      obtain ⟨z, hzT, hzR⟩ := IsConcreteLE.not_le_iff_exists.1 hT
      have hreal (r : ℝ) : (r : ℂ) ∈ T := hRT (RingHom.mem_range.2 ⟨r, rfl⟩)
      have him : z.im ≠ 0 := fun h0 =>
        hzR (RingHom.mem_range.2 ⟨z.re, Complex.ext (by simp) (by simp [h0])⟩)
      have hI : Complex.I ∈ T := by
        have e : Complex.I = (z - z.re) * ((z.im⁻¹ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [him]
        rw [e]
        exact T.mul_mem (T.sub_mem hzT (hreal _)) (hreal _)
      refine eq_top_iff.2 fun w _ => ?_
      rw [← Complex.re_add_im w]
      exact T.add_mem (hreal _) (T.mul_mem (hreal _) hI)

/-! ### The integers inside the rationals -/

-- The rationals whose reduced denominator is prime to `3`: a subring of `ℚ` that contains `2⁻¹`
-- but not `3⁻¹`.
private def denPrimeToThree : Subring ℚ where
  carrier := {q | ¬ 3 ∣ q.den}
  mul_mem' {a b} ha hb h :=
    ((Nat.prime_three.dvd_mul).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb h :=
    ((Nat.prime_three.dvd_mul).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Rat.neg_den] using ha

-- `ℤ ⊂ ℚ` is not a minimal ring extension: the ring of rationals with denominator prime to `3`
-- lies strictly between them.
example : ¬ (Int.castRingHom ℚ).range.IsMinimalRingExtension := by
  rw [isMinimalRingExtension_iff]
  rintro ⟨-, h⟩
  have hle : (Int.castRingHom ℚ).range ≤ denPrimeToThree := by
    rintro _ ⟨n, rfl⟩
    show ¬ 3 ∣ ((n : ℚ)).den
    simp
  rcases h denPrimeToThree hle with h | h
  · have h2 : (2⁻¹ : ℚ) ∈ denPrimeToThree := by
      show ¬ 3 ∣ (2⁻¹ : ℚ).den
      rw [Rat.inv_ofNat_den]
      decide
    rw [h] at h2
    obtain ⟨n, hn⟩ := RingHom.mem_range.1 h2
    have := congrArg Rat.den hn
    simp at this
  · have h3 : (3⁻¹ : ℚ) ∈ denPrimeToThree := h ▸ Subring.mem_top _
    exact h3 (by rw [Rat.inv_ofNat_den])

end MathlibExtTest.RingTheory.MinimalRingExtension
