/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classification of square roots of period two

## References

* A. S. Nimbran and P. Levrie, [*Patterns in Continued Fractions of Square Roots*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=8),
  JIS 26 (2023), Article 23.2.8, §3.1.1, equation (9), p. 8.
-/

namespace GenContFract

/-- **Square roots with period two.** Let $D$ be a positive nonsquare integer,
$a=\lfloor\sqrt D\rfloor$
and $r=D-a^2$. The continued fraction of $\sqrt D$ has least period two exactly when $r>1$ and
$r\mid 2a$. In that case its two repeating digits are $2a/r$ and $2a$, in that order.

Source: A. S. Nimbran and P. Levrie, [*Patterns in Continued Fractions of Square Roots*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=8),
§3.1.1, equation (9), p. 8. The combination of the two families by the remainder $r$ is derived
here. -/
public theorem sqrt_minimalPeriod_eq_two_iff {D : ℤ} (hD : 0 < D) (hns : ¬IsSquare D) :
    let z := √(D : ℝ)
    let a := ⌊z⌋
    let r := D - a ^ 2
    let f := fun x : ℝ ↦ (Int.fract x)⁻¹
    let y := f z
    (Function.minimalPeriod f y = 2 ↔ 1 < r ∧ r ∣ 2 * a) ∧
      (Function.minimalPeriod f y = 2 → ⌊y⌋ = 2 * a / r ∧ ⌊f y⌋ = 2 * a) := by
  intro z a r f y
  have irr : Irrational z := (irrational_sqrt_intCast_iff_of_nonneg hD.le).mpr hns
  have hyirr : Irrational y := (irr.sub_intCast a).inv
  have hδ : 0 < z - a := sub_pos.mpr ((Int.floor_le z).lt_of_ne fun h ↦ irr ⟨a, by simpa using h⟩)
  have hδ' : z - a < 1 := by linarith [Int.lt_floor_add_one z]
  have hy : 1 < y := one_lt_inv_iff₀.mpr ⟨hδ, hδ'⟩
  have hy₀ := zero_lt_one.trans hy
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  have h₀ : (r : ℝ) = z ^ 2 - a ^ 2 := by
    dsimp only [r]; push_cast; rw [Real.sq_sqrt (by exact_mod_cast hD.le)]
  have hr : (0 : ℝ) < r := by nlinarith [mul_pos hδ (show 0 < z + a by linarith)]
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hzy : (z - a) * y = 1 := mul_inv_cancel₀ hδ.ne'
  have hrY : (r : ℝ) * y = z + a := by linear_combination y * h₀ + (z + a) * hzy
  have he : (r : ℝ) * y ^ 2 - 2 * a * y - 1 = 0 := by linear_combination y * hrY + hzy
  have hfz : f (z + a) = y := by simp only [f, Int.fract_add_intCast, y]
  have per := @Function.minimalPeriod_eq_prime_iff ℝ f y 2 (⟨Nat.prime_two⟩)
  have backward (h : r ∣ 2 * a) : ⌊y⌋ = 2 * a / r ∧ f y = z + a := by
    let b := 2 * a / r
    have hb : (b : ℝ) * r = 2 * a := by exact_mod_cast Int.ediv_mul_cancel h
    have hfr : y - b = (z - a) / r := (eq_div_iff hr.ne').mpr (by linarith only [hrY, hb])
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrZ
    have hf : ⌊y⌋ = b := Int.floor_eq_iff.mpr ⟨by linarith [div_pos hδ hr],
      by linarith [(div_lt_one hr).mpr (lt_of_lt_of_le hδ' hr1)]⟩
    refine ⟨hf, ?_⟩
    change (y - ⌊y⌋)⁻¹ = _
    rw [hf, hfr, inv_div]
    rw [div_eq_mul_inv]; exact hrY
  have forward (h : Function.minimalPeriod f y = 2) : 1 < r ∧ r ∣ 2 * a := by
    obtain ⟨hret, hnot⟩ := per.mp h
    let b := ⌊y⌋
    let w := f y
    let c := ⌊w⌋
    have hyfr : 0 < y - b := sub_pos.mpr ((Int.floor_le y).lt_of_ne fun ht ↦
      hyirr ⟨b, by simpa using ht⟩)
    have hw : 1 < w := one_lt_inv_iff₀.mpr ⟨hyfr, Int.fract_lt_one y⟩
    have hc : 1 ≤ c := Int.le_floor.mpr (by simpa using hw.le)
    have hbW : (y - b) * w = 1 := mul_inv_cancel₀ hyfr.ne'
    have hret' : (w - c)⁻¹ = y := hret
    have hcy : (w - c) * y = 1 := by
      rw [← hret', mul_inv_cancel₀]; intro h; rw [h, inv_zero] at hret'; linarith
    have hpoly : (c : ℝ) * y ^ 2 - b * c * y - b = 0 := by
      linear_combination y * hbW - (y - b) * hcy
    have hlin : ((c * (r * b - 2 * a) : ℤ) : ℝ) * y = ((c - r * b : ℤ) : ℝ) := by
      push_cast; linear_combination (c : ℝ) * he - (r : ℝ) * hpoly
    have Hz : c * (r * b - 2 * a) = 0 := by
      by_contra H
      apply hyirr.ne_rational (c - r * b) (c * (r * b - 2 * a))
      rw [eq_div_iff (by exact_mod_cast H), mul_comm]; exact hlin
    have Hb := (mul_eq_zero.mp Hz).resolve_left (by omega)
    have div : r ∣ 2 * a := ⟨b, by omega⟩
    refine ⟨?_, div⟩
    by_contra! hle
    have hr1 : r = 1 := by omega
    have hyz : y = z + a := by simpa [hr1] using hrY
    exact hnot (by change f y = y; rw [hyz, hfz, hyz])
  refine ⟨⟨forward, fun h ↦ per.mpr ⟨?_, ?_⟩⟩, fun h ↦ ?_⟩
  · change f (f y) = y; rw [(backward h.2).2, hfz]
  · intro heq
    change f y = y at heq
    rw [(backward h.2).2] at heq
    have hr1 : (1 : ℝ) < r := by exact_mod_cast h.1
    nlinarith [mul_pos (sub_pos.mpr hr1) hy₀]
  · obtain ⟨hb, heq⟩ := backward (forward h).2
    exact ⟨hb, by rw [heq, Int.floor_add_intCast]; change a + a = _; ring⟩

end GenContFract
