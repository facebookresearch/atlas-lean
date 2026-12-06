/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.UniversalSideDivisor
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.NormNum

namespace MathlibExt.RingTheory

private theorem two_ne_zero : (2 : ℤ) ≠ 0 := by decide

private theorem two_not_isUnit : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff_natAbs_eq]
  decide

-- Compute the representatives modulo 2 directly, without the universal side divisor theorem.
example : ∃ a : ℤ, a = 2 ∧ a ≠ 0 ∧ ¬ IsUnit a ∧
    ∀ x : ℤ, ∃ u : ℤ, (u = 0 ∨ IsUnit u) ∧ a ∣ x - u := by
  refine ⟨2, rfl, two_ne_zero, two_not_isUnit, fun x => ⟨x % 2, ?_, x / 2, ?_⟩⟩
  · have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ isUnit_one)
  · omega

-- For a Gaussian integer x, take the parity r of re(x) + im(x). If k is the corresponding
-- quotient by 2, then (1 + i) * (k + (im(x) - k)i) = x - r.
example : ∃ a : GaussianInt, a = ⟨1, 1⟩ ∧ a ≠ 0 ∧ ¬ IsUnit a ∧
    ∀ x : GaussianInt, ∃ u : GaussianInt, (u = 0 ∨ IsUnit u) ∧ a ∣ x - u := by
  let a : GaussianInt := ⟨1, 1⟩
  have han : a.norm = 2 := by decide
  refine ⟨a, rfl, ?_, ?_, ?_⟩
  · intro ha
    rw [ha, Zsqrtd.norm_zero] at han
    contradiction
  · rw [← Zsqrtd.norm_eq_one_iff, han]
    decide
  · intro x
    let r := (x.re + x.im) % 2
    let k := (x.re + x.im) / 2
    refine ⟨(r : GaussianInt), ?_, ⟨k, x.im - k⟩, ?_⟩
    · have h : r = 0 ∨ r = 1 := by dsimp [r]; omega
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
    · ext
      · change x.re - r = 1 * k + (-1) * 1 * (x.im - k)
        dsimp [r, k]
        omega
      · change x.im - 0 = 1 * (x.im - k) + 1 * k
        omega

-- The client checks the minimizer clause for the usual integer division and absolute value.
example (x : ℤ) : ∃ u : ℤ, (u = 0 ∨ IsUnit u) ∧ (2 : ℤ) ∣ x - u := by
  have hZ : ¬ IsField ℤ := fun h =>
    two_not_isUnit (isUnit_iff_exists_inv.mpr (h.mul_inv_cancel two_ne_zero))
  let d (a : {a : ℤ // a ≠ 0}) := a.val.natAbs
  have hd (x b : ℤ) (hb : b ≠ 0) :
      ∃ q r : ℤ, x = b * q + r ∧ ∀ hr : r ≠ 0, d ⟨r, hr⟩ < d ⟨b, hb⟩ := by
    refine ⟨x / b, x % b, (Int.mul_ediv_add_emod x b).symm, fun _ => ?_⟩
    have hr := Int.emod_lt_abs x hb
    rw [Int.abs_eq_natAbs, ← Int.natAbs_of_nonneg (Int.emod_nonneg x hb)] at hr
    exact_mod_cast hr
  apply (exists_universal_side_divisor_of_euclidean_function hZ d hd).2
    2 two_ne_zero two_not_isUnit _ x
  intro b hb hbu
  have hp : b.natAbs ≠ 1 := fun h => hbu (Int.isUnit_iff_natAbs_eq.mpr h)
  change 2 ≤ b.natAbs
  omega

end MathlibExt.RingTheory
