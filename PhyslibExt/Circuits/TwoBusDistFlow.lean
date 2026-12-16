/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-bus DistFlow solvability

## i. Overview

A series line of impedance `r + ix` joins buses 1 and 0, with no shunts. Given the squared
voltage at bus 0 and the injections at bus 1, which squared voltages at bus 1 are possible?
Eliminating the squared current gives a monic quadratic. Conversely, each admissible root
determines the current magnitude squared and both injections at bus 0. The reconstruction
divides by the squared impedance, so it also covers a zero voltage at bus 1.

## ii. Key results

* `voltage_iff` characterizes all attainable squared voltages for nonzero series impedance.
* `solvable_iff` eliminates all unknowns from the feasibility test.
* `unitLine_solvable_iff` recovers the injection interval in Low's two-bus example.

## iii. References

* [S. H. Low, *Power System Analysis* (Example 5.3, equations 5.13a–c)][low2025psa].
-/

@[expose] public section

namespace PhyslibExt.Circuits.TwoBusDistFlow

/-- Two-bus DistFlow equations for a series line with resistance `r`, reactance `x` and
no shunts, oriented from bus 1 to bus 0. The inputs are squared voltage `v₀` at bus 0
and net injections `p, q` at bus 1 (positive for generation). The unknowns are the
injections `p₀, q₀` at bus 0, squared voltage `v` at bus 1 and squared current `ℓ`.
Both unknown squares must be nonnegative, with zero allowed.

Source: [S. H. Low, *Power System Analysis* (Example 5.3, equations 5.13a–c)][low2025psa]. -/
def IsSolution (r x v₀ p q p₀ q₀ v ℓ : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ ℓ ∧ p₀ - r * ℓ = -p ∧ q₀ - x * ℓ = -q ∧
    v - v₀ = 2 * (r * p + x * q) - (r ^ 2 + x ^ 2) * ℓ ∧ p ^ 2 + q ^ 2 = v * ℓ

-- Here a is the squared impedance, b the sum of the voltage roots and c the squared
-- apparent power. The sign of b rules out the pair of negative roots.
private lemma eliminate_current {a b c v : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (∃ ℓ : ℝ, 0 ≤ v ∧ 0 ≤ ℓ ∧ v + a * ℓ = b ∧ c = v * ℓ) ↔
      0 ≤ b ∧ 1 * (v * v) + -b * v + a * c = 0 := by
  constructor
  · rintro ⟨ℓ, hv, hℓ, rfl, rfl⟩
    exact ⟨add_nonneg hv (mul_nonneg ha.le hℓ), by ring⟩
  · rintro ⟨hb, he⟩
    have hprod : v * (b - v) = a * c := by linarith
    have hn : 0 ≤ v * (b - v) := hprod.symm ▸ mul_nonneg ha.le hc
    have hbounds : 0 ≤ v ∧ 0 ≤ b - v := by
      rcases mul_nonneg_iff.mp hn with h | h
      · exact h
      · constructor <;> linarith
    refine ⟨(b - v) / a, hbounds.1, div_nonneg hbounds.2 ha.le, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ ha.ne', add_sub_cancel]
    · rw [← mul_div_assoc, hprod, mul_div_cancel_left₀ _ ha.ne']

private lemma voltage_roots (a b c v : ℝ) :
    1 * (v * v) + -b * v + a * c = 0 ↔
      0 ≤ b ^ 2 - 4 * a * c ∧
        (v = (b + Real.sqrt (b ^ 2 - 4 * a * c)) / 2 ∨
         v = (b - Real.sqrt (b ^ 2 - 4 * a * c)) / 2) := by
  have hd : discrim 1 (-b) (a * c) = b ^ 2 - 4 * a * c := by unfold discrim; ring
  have roots (h : 0 ≤ b ^ 2 - 4 * a * c) :=
    quadratic_eq_zero_iff one_ne_zero (hd.trans (Real.mul_self_sqrt h).symm) v
  constructor
  · intro he
    have h : 0 ≤ b ^ 2 - 4 * a * c := by
      rw [← hd, discrim_eq_sq_of_quadratic_eq_zero he]
      exact sq_nonneg _
    exact ⟨h, by simpa only [neg_neg, mul_one] using (roots h).mp he⟩
  · rintro ⟨h, hv⟩
    exact (roots h).mpr (by simpa only [neg_neg, mul_one] using hv)

/-- For nonzero series impedance, set `b = v₀ + 2 (r p + x q)` and
`d = b² - 4 (r² + x²) (p² + q²)`. A squared voltage `v` at bus 1 is attainable exactly
when `b` and `d` are nonnegative and `v = (b ± √d) / 2`. The two roots coincide when
`d = 0`. Derived here from the equations defining `IsSolution`. -/
lemma voltage_iff {r x : ℝ} (hz : 0 < r ^ 2 + x ^ 2) (v₀ p q v : ℝ) :
    (∃ p₀ q₀ ℓ, IsSolution r x v₀ p q p₀ q₀ v ℓ) ↔
      let b := v₀ + 2 * (r * p + x * q)
      let d := b ^ 2 - 4 * (r ^ 2 + x ^ 2) * (p ^ 2 + q ^ 2)
      0 ≤ b ∧ 0 ≤ d ∧ (v = (b + Real.sqrt d) / 2 ∨ v = (b - Real.sqrt d) / 2) := by
  dsimp only
  rw [← voltage_roots, ← eliminate_current hz (add_nonneg (sq_nonneg p) (sq_nonneg q))]
  constructor
  · rintro ⟨p₀, q₀, ℓ, hv, hℓ, _, _, hdrop, hpower⟩
    exact ⟨ℓ, hv, hℓ, by linarith, hpower⟩
  · rintro ⟨ℓ, hv, hℓ, hdrop, hpower⟩
    exact ⟨r * ℓ - p, x * ℓ - q, ℓ, hv, hℓ, by ring, by ring, by linarith, hpower⟩

/-- With nonzero series impedance, a two-bus solution exists exactly when the sum of
the voltage roots and the discriminant are nonnegative. Derived here from `voltage_iff`. -/
lemma solvable_iff {r x : ℝ} (hz : 0 < r ^ 2 + x ^ 2) (v₀ p q : ℝ) :
    (∃ v p₀ q₀ ℓ, IsSolution r x v₀ p q p₀ q₀ v ℓ) ↔
      let b := v₀ + 2 * (r * p + x * q)
      0 ≤ b ∧ 0 ≤ b ^ 2 - 4 * (r ^ 2 + x ^ 2) * (p ^ 2 + q ^ 2) := by
  simp_rw [voltage_iff hz]
  exact ⟨fun ⟨_, hb, hd, _⟩ => ⟨hb, hd⟩,
    fun ⟨hb, hd⟩ => ⟨_, hb, hd, Or.inl rfl⟩⟩

/-- With `r = x = v₀ = 1` and zero reactive injection, the feasible active injections
at bus 1 form the closed interval with endpoints `(1 ± √2) / 2`.

Source: [S. H. Low, *Power System Analysis* (Example 5.3, part 1, p. 226)][low2025psa]. -/
lemma unitLine_solvable_iff (p : ℝ) :
    (∃ v p₀ q₀ ℓ, IsSolution 1 1 1 p 0 p₀ q₀ v ℓ) ↔
      (1 - Real.sqrt 2) / 2 ≤ p ∧ p ≤ (1 + Real.sqrt 2) / 2 := by
  rw [solvable_iff (by norm_num)]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (2 * p - 1) ^ 2 ≤ 2 ↔ |2 * p - 1| ≤ Real.sqrt 2 := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ)), ← sq_le_sq, hs]
  rw [abs_le] at he
  constructor
  · rintro ⟨_, hd⟩
    obtain ⟨hl, hu⟩ := he.mp (by linarith)
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have h := he.mpr ⟨by linarith, by linarith⟩
    have hle : Real.sqrt 2 ≤ 2 := by nlinarith
    constructor <;> linarith

end PhyslibExt.Circuits.TwoBusDistFlow
