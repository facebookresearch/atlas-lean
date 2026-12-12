/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.CharacteristicRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for characteristic roots

For the density `exp (-t)` and `β = V = μ = γ = 1`, `k₁ = 0`, the transform at the
threshold is `1 / 2`. Coupling `k₂ = 1` gives stability, whereas `k₂ = 3` gives a
strictly positive real root.

Source: T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models
and state dependent distributed delay differential equations", Mathematical Biosciences and
Engineering 16(5) (2019), 5419–5450, Section 3.1, equation (3.7) and Proposition 3.2,
pages 5426–5429, https://doi.org/10.3934/mbe.2019270.
-/

namespace DomainsTest.Biology.CharacteristicRoots

open MeasureTheory WantedExt.Biology.CharacteristicRootsWanted

private lemma density_integrable :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0

private lemma density_mass : ∫ t : ℝ in Set.Ici 0, Real.exp (-t) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0

private lemma density_transform :
    laplace (complexZeroExtension (fun t : ℝ => Real.exp (-t))) 1 = (1 / 2 : ℂ) := by
  unfold laplace
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, Complex.exp ((-2 : ℂ) * (t : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [complexZeroExtension,
        Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) from ht.le), smul_eq_mul,
        Complex.ofReal_exp, Complex.ofReal_neg]
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi (a := -2) (by norm_num) 0]
      norm_num

/-- Positive coupling below the threshold forces every characteristic root into the left
half-plane for a normalized exponential density. -/
example : ∀ z : ℂ,
    IsCharacteristicRoot (fun t : ℝ => Real.exp (-t)) 1 1 1 0 1 1 z → z.re < 0 := by
  have h := characteristic_roots (fun t : ℝ => Real.exp (-t))
    (fun t _ => (Real.exp_pos _).le) density_integrable density_mass
    1 1 1 0 1 1 (by norm_num) (by norm_num) (by norm_num)
  apply h.1
  norm_num [density_transform]

/-- Coupling above the threshold produces a strictly positive real characteristic root,
including absolute convergence of its Laplace transform. -/
example : ∃ r : ℝ, 0 < r ∧
    IsCharacteristicRoot (fun t : ℝ => Real.exp (-t)) 1 1 1 0 3 1 (r : ℂ) := by
  have h := characteristic_roots (fun t : ℝ => Real.exp (-t))
    (fun t _ => (Real.exp_pos _).le) density_integrable density_mass
    1 1 1 0 3 1 (by norm_num) (by norm_num) (by norm_num)
  apply h.2
  norm_num [density_transform]

end DomainsTest.Biology.CharacteristicRoots
