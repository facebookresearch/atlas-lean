/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# Periodic orbits of circle homeomorphisms with rational rotation number

For a bijective lift `f` of a degree-one circle map, the translation number is rational iff `f` has a
periodic point modulo `ℤ`. Moreover, if `τ f = m / q` in lowest terms, then `f^q` has a point with
`f^q x = x + m`, every periodic point `x` (mod `ℤ`) satisfies `f^q x = x + m`, and all its periods are
multiples of `q`.

## Main declarations

* `CircleDeg1Lift.translationNumber_rat_iff_and_periodic_structure`
-/

@[expose] public section

open Function

namespace CircleDeg1Lift

/-- For a bijective `f : CircleDeg1Lift`: `τ f ∈ ℚ` iff `f` has a periodic point mod `ℤ`; and if
`τ f = m / q` in lowest terms, then `f^q` has a point with `f^q x = x + m`, and every periodic point `x`
satisfies `f^q x = x + m` and has all its periods divisible by `q`. -/
theorem translationNumber_rat_iff_and_periodic_structure (f : CircleDeg1Lift) (hbij : Bijective f) :
    ((∃ (m : ℤ) (q : ℕ), 0 < q ∧
        f.translationNumber = (m : ℝ) / (q : ℝ)) ↔
      ∃ (x : ℝ) (n : ℕ) (k : ℤ), 0 < n ∧ (f ^ n) x = x + (k : ℝ)) ∧
    ∀ (m : ℤ) (q : ℕ), 0 < q → Nat.Coprime m.natAbs q →
      f.translationNumber = (m : ℝ) / (q : ℝ) →
      (∃ x : ℝ, (f ^ q) x = x + (m : ℝ)) ∧
      ∀ x : ℝ, (∃ (n : ℕ) (k : ℤ), 0 < n ∧ (f ^ n) x = x + (k : ℝ)) →
        (f ^ q) x = x + (m : ℝ) ∧
        ∀ (n : ℕ) (k : ℤ), 0 < n → (f ^ n) x = x + (k : ℝ) → q ∣ n := by
  have hf : Continuous f := f.continuous_iff_surjective.mpr hbij.2
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨m, q, hq, hrot⟩
      obtain ⟨x, hx⟩ := (f.translationNumber_eq_rat_iff hf hq).mp hrot
      exact ⟨x, q, m, hq, hx⟩
    · rintro ⟨x, n, k, hn, hx⟩
      exact ⟨k, n, hn, f.translationNumber_of_map_pow_eq_add_int hx hn⟩
  · intro m q hq hcop hrot
    refine ⟨(f.translationNumber_eq_rat_iff hf hq).mp hrot, ?_⟩
    intro x hx
    have period_dvd :
        ∀ (n : ℕ) (k : ℤ), 0 < n → (f ^ n) x = x + (k : ℝ) → q ∣ n := by
      intro n k hn hper
      have hfrac : (m : ℝ) / (q : ℝ) = (k : ℝ) / (n : ℝ) :=
        hrot.symm.trans (f.translationNumber_of_map_pow_eq_add_int hper hn)
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hcrossR : (m : ℝ) * (n : ℝ) = (k : ℝ) * (q : ℝ) :=
        (div_eq_div_iff hq0 hn0).mp hfrac
      have hcrossZ : m * (n : ℤ) = k * (q : ℤ) := by
        exact_mod_cast hcrossR
      have habs : m.natAbs * n = k.natAbs * q := by
        have h := congrArg Int.natAbs hcrossZ
        simpa [Int.natAbs_mul] using h
      have hqdvd : q ∣ m.natAbs * n := by
        rw [habs]
        exact dvd_mul_left q k.natAbs
      exact (hcop.symm.dvd_mul_left).mp hqdvd
    obtain ⟨n, k, hn, hper⟩ := hx
    have hqn : q ∣ n := period_dvd n k hn hper
    obtain ⟨r, rfl⟩ := hqn
    have hr : 0 < r := by
      by_contra hr
      have : r = 0 := Nat.eq_zero_of_not_pos hr
      subst r
      simp at hn
    have hfrac : (m : ℝ) / (q : ℝ) = (k : ℝ) / ((q * r : ℕ) : ℝ) :=
      hrot.symm.trans (f.translationNumber_of_map_pow_eq_add_int hper hn)
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hqr0 : ((q * r : ℕ) : ℝ) ≠ 0 := by positivity
    have hcrossR : (m : ℝ) * ((q * r : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) :=
      (div_eq_div_iff hq0 hqr0).mp hfrac
    have hcrossZ : m * ((q * r : ℕ) : ℤ) = k * (q : ℤ) := by
      exact_mod_cast hcrossR
    have hk : k = m * (r : ℤ) := by
      apply mul_right_cancel₀ (show (q : ℤ) ≠ 0 by omega)
      calc
        k * (q : ℤ) = m * ((q * r : ℕ) : ℤ) := hcrossZ.symm
        _ = (m * (r : ℤ)) * (q : ℤ) := by push_cast; ring
    have hiter : ((f ^ q : CircleDeg1Lift) : ℝ → ℝ)^[r] x =
        x + (r : ℝ) * (m : ℝ) := by
      rw [← CircleDeg1Lift.coe_pow, ← pow_mul, hper, hk]
      push_cast
      ring
    exact ⟨((f ^ q).iterate_pos_eq_iff hr).mp hiter, period_dvd⟩

end CircleDeg1Lift
