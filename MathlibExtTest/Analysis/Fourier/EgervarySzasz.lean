/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.EgervarySzasz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EgervarySzaszTest
open Real Complex Finset TrigonometricPolynomial
open scoped ComplexOrder ComplexConjugate

-- Bandwidth 5, k=2: the floor is 2, not 5/2, so the sharp ratio is cos(π/4)=√2/2.
example : ∃ c : ℤ → ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ ∑ j ∈ Icc (-5 : ℤ) 5, c j * z ^ j) ∧ 0 < (c 0).re ∧
      ‖c 2‖ = (c 0).re * (√2 / 2) := by
  simpa only [show 5 / 2 = 2 by decide, show (2 : ℝ) + 2 = 4 by norm_num, Real.cos_pi_div_four,
    Nat.cast_ofNat] using egervary_szasz_sharp 5 2 (by decide) (by decide)

-- Nonreal coefficients: |1+iz³|² = 2 + iz³ − iz⁻³ has c₀=2 and |c₃|=1.
private def c (j : ℤ) : ℂ := (if j = 0 then 2 else 0) + (if j = 3 then I else 0) +
  (if j = -3 then -I else 0)

private lemma evaluation {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ j ∈ Icc (-4 : ℤ) 4, c j * z ^ j) = ((‖1 + I * z ^ 3‖ ^ 2 : ℝ) : ℂ) := by
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  simp only [c, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq']
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one, map_mul, Complex.conj_I,
    map_pow, ← Complex.inv_eq_conj hz]
  norm_num; field_simp [zn]; ring_nf; rw [Complex.I_sq]; ring

example : ‖c 3‖ = (c 0).re / 2 ∧ ‖c 3‖ ≤ (c 0).re * Real.cos (π / 3) := by
  refine ⟨by norm_num [c], ?_⟩
  have h := egervary_szasz 4 3 (by decide) (by decide) c (fun z hz ↦ by
    change 0 ≤ ∑ j ∈ Icc (-4 : ℤ) 4, c j * z ^ j
    rw [evaluation hz]; exact_mod_cast sq_nonneg ‖1 + I * z ^ (3 : ℕ)‖)
  simpa only [show 4 / 3 = 1 by decide, Nat.cast_one, Nat.cast_ofNat,
    show (1 : ℝ) + 2 = 3 by norm_num] using h

-- Fejér's first-coefficient inequality at bandwidth 2.
example (c : ℤ → ℂ) (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ ∑ j ∈ Icc (-2 : ℤ) 2, c j * z ^ j) :
    ‖c 1‖ ≤ (c 0).re * (√2 / 2) := by
  simpa only [Nat.div_one, Nat.cast_ofNat, Nat.cast_one, show (2 : ℝ) + 2 = 4 by norm_num,
    Real.cos_pi_div_four] using egervary_szasz 2 1 (by decide) (by decide) c h

end EgervarySzaszTest
