/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.HelfrichSphereStability
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict stability of the Helfrich sphere

For positive bending modulus and radius, the finite spherical second variation is strictly
positive on every nonzero perturbation satisfying the linearized volume constraint and having
no translation modes exactly below the critical pressure. The pressure gap bounds each
higher-mode coefficient; a unit degree-two mode detects the boundary.

## References

* Z. C. Tu and Z. C. Ou-Yang, *Elastic Theory of Low-Dimensional Continua and Its Applications in
  Bio- and Nano-Structures*, Journal of Computational and Theoretical Nanoscience 5 (2008),
  422–448, §III.B.2, p. 431, mode formula before Eq. (83) and critical pressure in Eq. (83).
  The strict criterion is a consequence of these formulas after removing the volume and
  translation modes.
* Ou-Yang Zhong-can and W. Helfrich, *Instability and Deformation of a Spherical Vesicle by
  Pressure*, Physical Review Letters 59 (1987), 2486–2488 (original critical pressure).
* The degree-two witness follows `secondVariation_nonneg_iff` in
  `Domains.Biology.Biophysics.HelfrichSphereStability` and uses its public mode lemmas.
-/

@[expose] public section

open WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

namespace Domains.Biology.Biophysics.HelfrichSphereStrictStability

/-- **Strict stability criterion** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008, with the
translations excluded): for `k_c > 0` and `R > 0`, the second variation is positive on every
finite expansion with `a_{00} = 0`, all `l = 1` coefficients zero, and some coefficient `a_{lm}`
with `l < L` nonzero, iff `p < p_c`.

Source: Tu and Ou-Yang (2008), critical pressure; Ou-Yang and Helfrich (1987). -/
theorem secondVariation_pos_iff (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    (∀ (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ), a 0 0 = 0 → (∀ m, a 1 m = 0) →
        (∃ l < L, ∃ m, a l m ≠ 0) → 0 < secondVariation kc c₀ R p L a) ↔
      p < criticalPressure kc c₀ R := by
  have hmode₂ : modeCoeff kc c₀ R p 2 = 2 * R * (criticalPressure kc c₀ R - p) := by
    rw [modeCoeff_eq_pressureGap _ _ _ _ _ hR.ne']
    norm_num [show R / 2 * 4 = 2 * R by ring]
  constructor
  · intro h
    let a (l : ℕ) (m : Fin (2 * l + 1)) : ℂ := if l = 2 ∧ m.val = 0 then 1 else 0
    have hs (i : ℕ) (_ : i < 3) (n : Fin (2 * i + 1))
        (hn : i ≠ 2 ∨ n.val ≠ (0 : Fin (2 * 2 + 1)).val) : a i n = 0 := by
      rcases hn with hn | hn
      · simp [a, hn]
      · simp only [Fin.val_zero] at hn
        simp only [a, hn, and_false, ite_false]
    have h₂ := h 3 a (by simp [a]) (fun m => by simp [a])
      ⟨2, by decide, 0, by simp [a]⟩
    rw [secondVariation_single_mode kc c₀ R p (0 : Fin (2 * 2 + 1)) (by decide) hs] at h₂
    simp only [a, Fin.val_zero, and_self, ↓reduceIte, norm_one, one_pow, one_mul, hmode₂] at h₂
    exact sub_pos.mp (pos_of_mul_pos_right h₂ (by positivity))
  · intro hp L a h₀ h₁ ha
    have hzero (m : Fin (2 * 0 + 1)) : a 0 m = 0 := by
      have hm : m = 0 := by
        apply Fin.ext
        have hm := m.isLt
        omega
      simpa only [hm] using h₀
    obtain ⟨l, hlL, m, hm⟩ := ha
    have hl : 2 ≤ l := by
      by_contra! h
      interval_cases l
      · exact hm (hzero m)
      · exact hm (h₁ m)
    have hnonneg (i : ℕ) (n : Fin (2 * i + 1)) :
        0 ≤ ‖a i n‖ ^ 2 * modeCoeff kc c₀ R p i := by
      match i with
      | 0 => simp [hzero]
      | 1 => simp [h₁]
      | i + 2 =>
        exact mul_nonneg (sq_nonneg _)
          (modeCoeff_nonneg_of_le_criticalPressure _ _ _ _ _ hkc hR (by omega) hp.le)
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have h6 : (6 : ℝ) ≤ l * ((l : ℝ) + 1) := by nlinarith
    have hpos : 0 < modeCoeff kc c₀ R p l := by
      rw [modeCoeff_eq_pressureGap _ _ _ _ _ hR.ne']
      exact mul_pos (mul_pos (by positivity) (by linarith))
        (add_pos_of_pos_of_nonneg (sub_pos.mpr hp)
          (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h6)) (by positivity)))
    unfold secondVariation
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun n _ => hnonneg i n) ?_
    refine ⟨l, Finset.mem_range.mpr hlL, Finset.sum_pos' (fun n _ => hnonneg l n) ?_⟩
    exact ⟨m, Finset.mem_univ _, mul_pos (pow_pos (norm_pos_iff.mpr hm) _) hpos⟩

end Domains.Biology.Biophysics.HelfrichSphereStrictStability
