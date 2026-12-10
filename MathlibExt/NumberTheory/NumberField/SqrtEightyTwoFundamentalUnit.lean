/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# The fundamental unit of the quadratic ring of radicand 82

## References

* K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
  §2, Example 2.2, p. 2.
-/

namespace Zsqrtd

private def epsilon : (Zsqrtd 82)ˣ :=
  ⟨⟨9, 1⟩, ⟨-9, 1⟩, by decide, by decide⟩

private noncomputable abbrev emb := toReal (by decide : (0 : ℤ) ≤ 82)
private noncomputable abbrev φ := Units.map emb.toMonoidHom

private lemma embedded (z : Zsqrtd 82) : emb z = (z.re : ℝ) + z.im * Real.sqrt 82 := by
  simp [emb, toReal, lift_apply_apply]

private lemma eps_val : (φ epsilon : ℝ) = 9 + Real.sqrt 82 := by
  change emb (⟨9, 1⟩ : Zsqrtd 82) = _
  simp

private lemma fundamental_interval (v : (Zsqrtd 82)ˣ) (hlo : 1 ≤ (φ v : ℝ))
    (hhi : (φ v : ℝ) < (φ epsilon : ℝ)) : v = 1 := by
  let a := (v : Zsqrtd 82).re
  let b := (v : Zsqrtd 82).im
  let s := Real.sqrt 82
  let t := (a : ℝ) + b * s
  let t' := (a : ℝ) - b * s
  have hv : (φ v : ℝ) = t := embedded _
  rw [hv] at hlo hhi
  rw [eps_val] at hhi
  have hs2 : s ^ 2 = 82 := Real.sq_sqrt (by norm_num)
  have hs9 : 9 < s := by dsimp [s]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs10 : s < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnorm := Int.isUnit_iff.mp ((isUnit_iff_norm_isUnit _).mp v.isUnit)
  change a*a - 82*b*b = 1 ∨ a*a - 82*b*b = -1 at hnorm
  have hprod : t * t' = 1 ∨ t * t' = -1 := by
    have he : t * t' = ((a*a - 82*b*b : ℤ) : ℝ) := by
      dsimp [t, t']; push_cast; linear_combination -(b : ℝ)^2 * hs2
    rcases hnorm with h | h <;> simp [he, h]
  have habs : -1 ≤ t' ∧ t' ≤ 1 := by
    constructor
    · by_contra! hf
      have hmul := mul_le_mul_of_nonpos_right hlo (by linarith : t' ≤ 0)
      rcases hprod with h | h <;> linarith
    · by_contra! hf
      have hmul := mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ t')
      rcases hprod with h | h <;> linarith
  have hb : 0 ≤ b ∧ b < 2 := by
    have ht : t - t' = 2 * (b : ℝ) * s := by dsimp [t, t']; ring
    have h₀ : (0 : ℝ) ≤ b := by
      by_contra! h
      nlinarith [mul_neg_of_neg_of_pos h (by linarith : 0 < s)]
    have h₂ : (b : ℝ) < 2 := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ s)
      change t < 9 + s at hhi
      linarith [habs.1]
    exact_mod_cast And.intro h₀ h₂
  have hb0 : b = 0 := by
    by_contra h
    have hb1 : b = 1 := by omega
    have hlow : (-9 : ℝ) < a := by dsimp [t] at hlo; rw [hb1] at hlo; push_cast at hlo; linarith
    have hupp : (a : ℝ) < 9 := by
      change t < 9 + s at hhi
      dsimp [t] at hhi
      simp [hb1] at hhi
      linarith
    have hl : -9 < a := by exact_mod_cast hlow
    have hu : a < 9 := by exact_mod_cast hupp
    rw [hb1] at hnorm
    rcases hnorm with h | h <;> nlinarith [mul_nonneg (by omega : 0 ≤ a+8) (by omega : 0 ≤ 8-a)]
  have ha1 : a = 1 := by
    dsimp [t] at hlo
    simp only [hb0, Int.cast_zero, zero_mul, mul_zero, add_zero, sub_zero] at hlo hnorm
    have : (1 : ℤ) ≤ a := by exact_mod_cast hlo
    rcases hnorm with h | h <;> nlinarith [sq_nonneg (a-1)]
  exact Units.ext (Zsqrtd.ext ha1 hb0)

private lemma positive_is_power (u : (Zsqrtd 82)ˣ) (hu : 0 < (φ u : ℝ)) :
    ∃ k : ℤ, u = epsilon ^ k := by
  have he : 1 < (φ epsilon : ℝ) := by rw [eps_val]; linarith [Real.sqrt_nonneg 82]
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow hu he
  let v := u / epsilon ^ k
  have hv : (φ v : ℝ) = (φ u : ℝ) / (φ epsilon : ℝ) ^ k := by simp [v, Units.val_zpow_eq_zpow_val]
  have hp := zpow_pos (zero_lt_one.trans he) k
  have hlow : 1 ≤ (φ v : ℝ) := by rwa [hv, le_div_iff₀ hp, one_mul]
  have hhigh : (φ v : ℝ) < (φ epsilon : ℝ) := by
    rw [hv, div_lt_iff₀ hp, mul_comm, ← zpow_add_one₀ (ne_of_gt (zero_lt_one.trans he))]
    exact h₂
  exact ⟨k, div_eq_one.mp (fundamental_interval v hlow hhigh)⟩

/-- **Fundamental unit for $\mathbb Z[\sqrt{82}]$.** The element $\varepsilon=9+\sqrt{82}$
is a unit, and every unit is $\varepsilon^k$ or $-\varepsilon^k$ for some $k\in\mathbb Z$.

Source: K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
§2, Example 2.2, p. 2. -/
public theorem exists_fundamentalUnit_eightyTwo :
    ∃ ε : (Zsqrtd 82)ˣ, (ε : Zsqrtd 82) = ⟨9, 1⟩ ∧
      ∀ u : (Zsqrtd 82)ˣ, ∃ k : ℤ, u = ε ^ k ∨ u = -(ε ^ k) := by
  refine ⟨epsilon, rfl, fun u => ?_⟩
  rcases lt_or_gt_of_ne (Units.ne_zero (φ u)) with hn | hp
  · have h : 0 < (φ (-u) : ℝ) := by
      change 0 < emb (-(u : Zsqrtd 82))
      rw [map_neg]
      exact neg_pos.mpr hn
    obtain ⟨k, hk⟩ := positive_is_power (-u) h
    exact ⟨k, .inr (neg_eq_iff_eq_neg.mp hk)⟩
  · obtain ⟨k, hk⟩ := positive_is_power u hp
    exact ⟨k, .inl hk⟩

end Zsqrtd
