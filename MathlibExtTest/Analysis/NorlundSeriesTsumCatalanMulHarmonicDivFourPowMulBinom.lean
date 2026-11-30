/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HalfIntegerHarmonic
import MathlibExt.Analysis.NorlundSeriesTsumCatalanMulHarmonicDivFourPowMulBinom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.CatalanDigammaNatSpecialization
import MathlibExt.Analysis.CatalanSeriesSpecialValues
import MathlibExt.Analysis.CentralBinomDigammaSeries
import MathlibExt.Analysis.CentralBinomSeriesSpecialValues
import MathlibExt.Analysis.OddWeightedCatalanSeries
import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts

/-! # Special values of the Catalan harmonic series -/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumCatalanMulHarmonicDivFourPowMulBinom

-- At `z = 1` the harmonic weight is an ordinary harmonic number and the binomial
-- denominator is `n + 1`, giving identity (9) of Adegoke and Frontczak.
example :
    ∑' n : ℕ, (catalan n : ℝ) / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) =
      8 - 2 * Real.pi ^ 2 / 3 := by
  have hmain := MetaMathlibExt.tsum_catalan_mul_harmonic_div_four_pow_mul_binom
    (z := (1 : ℂ)) (by norm_num)
  have hprod : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, ((1 : ℂ) + j) / j) = (n : ℂ) + 1 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty]
      simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      field_simp
      ring
  have hLHS : (∑' n : ℕ, (catalan n : ℂ)
      * (Complex.digamma ((n : ℂ) + 1 + 1) + Real.eulerMascheroniConstant)
        / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, ((1 : ℂ) + j) / j))
      = ((∑' n : ℕ, (catalan n : ℝ) / 4 ^ n * (harmonic (n + 1) : ℝ)
        / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [hprod n]
    have halign : (n : ℂ) + 1 + 1 = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [halign, Complex.digamma_nat_add_one]
    push_cast
    have eH : (harmonic (n + 1) : ℂ) - Real.eulerMascheroniConstant
        + Real.eulerMascheroniConstant = (harmonic (n + 1) : ℂ) := by ring
    rw [eH, div_mul_eq_div_div]
    congr 1
    ring
  have hRHS : 2 * (Complex.digamma 1 - Complex.digamma (1 + 1 / 2)) *
        (1 - 1 * (Complex.digamma (1 + 1) + Real.eulerMascheroniConstant)) +
        2 * 1 * ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 - 1 / ((j : ℂ) + 1 + 1 / 2) ^ 2)
      = ((8 - 2 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    have hH1 : (Complex.digamma ((1 : ℂ) + 1) + Real.eulerMascheroniConstant) = 1 := by
      have hdig := Complex.digamma_nat_add_one 1
      have h1 : ((1 : ℕ) : ℂ) + 1 = (1 : ℂ) + 1 := by simp
      have hhar1 : harmonic 1 = 1 := by norm_num [harmonic_succ, harmonic_zero]
      rw [← h1, hdig, hhar1]
      simp
    have hvanish : (2 : ℂ) * (Complex.digamma 1 - Complex.digamma (1 + 1 / 2))
        * (1 - 1 * (Complex.digamma (1 + 1) + Real.eulerMascheroniConstant)) = 0 := by
      rw [hH1]
      ring
    have hgapval : (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 - 1 / ((j : ℂ) + 1 + 1 / 2) ^ 2 : ℂ))
        = 4 - 2 * riemannZeta 2 := by
      have hlem := (MetaMathlibExt.harmonic_nat_sub_half_values 1).2.1
      have hcong : (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 - 1 / ((j : ℂ) + 1 + 1 / 2) ^ 2 : ℂ))
          = ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 - 1 / ((j : ℂ) + (1 : ℕ) + 1 / 2) ^ 2 : ℂ) := by
        apply tsum_congr
        intro j
        simp only [Nat.cast_one]
      rw [hcong, hlem]
      have hsum1 : (∑ j ∈ Finset.range 1, (1 / (2 * (j : ℂ) + 1) ^ 2 : ℂ)) = 1 := by
        rw [Finset.sum_range_one]
        norm_num
      rw [hsum1]
      ring
    have hζ : riemannZeta (2 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide)]
      simpa using (Complex.hasSum_ofReal.mpr hasSum_zeta_two).tsum_eq
    rw [hvanish, hgapval, hζ]
    push_cast
    ring
  have hconcl := hLHS.symm.trans (hmain.trans hRHS)
  exact Complex.ofReal_injective hconcl

-- At `z = 2` the factor `1 - z * (ψ (z + 1) + γ)` equals `-2`, so the
-- digamma-difference term survives and this test exercises it.
example :
    ∑' n : ℕ, (catalan n : ℝ) / 4 ^ n * (harmonic (n + 2) : ℝ)
      / (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) =
      184 / 9 - 8 * Real.log 2 - 4 * Real.pi ^ 2 / 3 := by
  have hmain := MetaMathlibExt.tsum_catalan_mul_harmonic_div_four_pow_mul_binom
    (z := (2 : ℂ)) (by norm_num)
  have hprod : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, ((2 : ℂ) + j) / j)
      = ((n : ℂ) + 1) * ((n : ℂ) + 2) / 2 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty]
      norm_num
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      field_simp
      ring
  have hLHS : (∑' n : ℕ, (catalan n : ℂ)
      * (Complex.digamma ((n : ℂ) + 2 + 1) + Real.eulerMascheroniConstant)
        / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, ((2 : ℂ) + j) / j))
      = ((∑' n : ℕ, (catalan n : ℝ) / 4 ^ n * (harmonic (n + 2) : ℝ)
        / (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [hprod n]
    have halign : (n : ℂ) + 2 + 1 = ((n + 2 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [halign, Complex.digamma_nat_add_one]
    push_cast
    have eH : (harmonic (n + 2) : ℂ) - Real.eulerMascheroniConstant
        + Real.eulerMascheroniConstant = (harmonic (n + 2) : ℂ) := by ring
    rw [eH, div_mul_eq_div_div]
    congr 1
    ring
  have hRHS : 2 * (Complex.digamma 2 - Complex.digamma (2 + 1 / 2)) *
        (1 - 2 * (Complex.digamma (2 + 1) + Real.eulerMascheroniConstant)) +
        2 * 2 * ∑' j : ℕ, (1 / ((j : ℂ) + 2) ^ 2 - 1 / ((j : ℂ) + 2 + 1 / 2) ^ 2)
      = ((184 / 9 - 8 * Real.log 2 - 4 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    have hH2 : (Complex.digamma ((2 : ℂ) + 1) + Real.eulerMascheroniConstant)
        = 3 / 2 := by
      have hdig := Complex.digamma_nat_add_one 2
      have h2 : ((2 : ℕ) : ℂ) + 1 = (2 : ℂ) + 1 := by simp
      have hhar2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ, harmonic_zero]
      rw [← h2, hdig, hhar2]
      push_cast
      ring
    have hfactor : (1 : ℂ) - 2 * (Complex.digamma (2 + 1)
        + Real.eulerMascheroniConstant) = -2 := by
      rw [hH2]
      norm_num
    have hψ2 : Complex.digamma 2 = 1 - Real.eulerMascheroniConstant := by
      have hdig := Complex.digamma_nat_add_one 1
      have h1 : ((1 : ℕ) : ℂ) + 1 = (2 : ℂ) := by norm_num
      have hhar1 : harmonic 1 = 1 := by norm_num [harmonic_succ, harmonic_zero]
      rw [← h1, hdig, hhar1]
      simp
    have hψ52 : Complex.digamma (2 + 1 / 2)
        = 8 / 3 - 2 * Complex.log 2 - Real.eulerMascheroniConstant := by
      have hhalf := (MetaMathlibExt.harmonic_nat_sub_half_values 2).1
      have h2 : ((2 : ℕ) : ℂ) + 1 / 2 = (2 : ℂ) + 1 / 2 := by simp
      have hsum : (∑ j ∈ Finset.range 2, (1 / (2 * (j : ℂ) + 1) : ℂ)) = 4 / 3 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      rw [h2, hsum] at hhalf
      linear_combination hhalf
    have hdiff : Complex.digamma 2 - Complex.digamma (2 + 1 / 2)
        = 2 * Complex.log 2 - 5 / 3 := by
      rw [hψ2, hψ52]
      ring
    have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by simp
    have hC0 : Summable (fun n : ℕ ↦ (1 / (n : ℂ) ^ 2 : ℂ)) := by
      have h := (Complex.hasSum_ofReal.mpr hasSum_zeta_two).summable
      simpa using h
    have hζ2 : riemannZeta (2 : ℂ) = ∑' n : ℕ, (1 / (n : ℂ) ^ 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        zeta_nat_eq_tsum_of_gt_one (by decide)]
    have hC1 : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + 1) ^ 2 : ℂ)) := by
      have h : Summable (fun j : ℕ ↦ (1 / (((j + 1 : ℕ)) : ℂ) ^ 2 : ℂ)) :=
        (summable_nat_add_iff 1).mpr hC0
      have heq : (fun j : ℕ ↦ (1 / ((j : ℂ) + 1) ^ 2 : ℂ))
          = (fun j : ℕ ↦ (1 / (((j + 1 : ℕ)) : ℂ) ^ 2 : ℂ)) := by
        funext j
        congr 1
        congr 1
        push_cast; ring
      rw [heq]
      exact h
    have hshift1 : (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 : ℂ)) = riemannZeta 2 := by
      have h0 : (∑' n : ℕ, (1 / (n : ℂ) ^ 2 : ℂ))
          = (1 / (((0 : ℕ)) : ℂ) ^ 2 : ℂ)
            + ∑' j : ℕ, (1 / (((j + 1 : ℕ)) : ℂ) ^ 2 : ℂ) :=
        hC0.tsum_eq_zero_add
      have hf0 : (1 / (((0 : ℕ)) : ℂ) ^ 2 : ℂ) = 0 := by simp
      have hsh : (∑' j : ℕ, (1 / (((j + 1 : ℕ)) : ℂ) ^ 2 : ℂ))
          = ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 : ℂ) := by
        apply tsum_congr
        intro j
        congr 1
        congr 1
        push_cast; ring
      rw [hζ2, h0, hf0, zero_add, hsh]
    have hC2 : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + 2) ^ 2 : ℂ)) := by
      have h : Summable
          (fun j : ℕ ↦ (1 / ((((j + 1 : ℕ)) : ℂ) + 1) ^ 2 : ℂ)) :=
        (summable_nat_add_iff 1).mpr hC1
      have heq : (fun j : ℕ ↦ (1 / ((j : ℂ) + 2) ^ 2 : ℂ))
          = (fun j : ℕ ↦ (1 / ((((j + 1 : ℕ)) : ℂ) + 1) ^ 2 : ℂ)) := by
        funext j
        congr 1
        congr 1
        push_cast; ring
      rw [heq]
      exact h
    have hshift2 : (∑' j : ℕ, (1 / ((j : ℂ) + 2) ^ 2 : ℂ))
        = riemannZeta 2 - 1 := by
      have h0 : (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 : ℂ))
          = (1 / ((((0 : ℕ)) : ℂ) + 1) ^ 2 : ℂ)
            + ∑' j : ℕ, (1 / ((((j + 1 : ℕ)) : ℂ) + 1) ^ 2 : ℂ) :=
        hC1.tsum_eq_zero_add
      have hg0 : (1 / ((((0 : ℕ)) : ℂ) + 1) ^ 2 : ℂ) = 1 := by simp
      have hsh : (∑' j : ℕ, (1 / ((((j + 1 : ℕ)) : ℂ) + 1) ^ 2 : ℂ))
          = ∑' j : ℕ, (1 / ((j : ℂ) + 2) ^ 2 : ℂ) := by
        apply tsum_congr
        intro j
        congr 1
        congr 1
        push_cast; ring
      rw [hg0, hshift1, hsh] at h0
      linear_combination -h0
    have hRsumm : Summable (fun j : ℕ ↦ (1 / ((j : ℝ) + 1) ^ 2 : ℝ)) := by
      have h : Summable (fun j : ℕ ↦ (1 / (((j + 1 : ℕ)) : ℝ) ^ 2 : ℝ)) :=
        (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
      have heq : (fun j : ℕ ↦ (1 / ((j : ℝ) + 1) ^ 2 : ℝ))
          = (fun j : ℕ ↦ (1 / (((j + 1 : ℕ)) : ℝ) ^ 2 : ℝ)) := by
        funext j
        congr 1
        congr 1
        push_cast; ring
      rw [heq]
      exact h
    have hC52 : Summable
        (fun j : ℕ ↦ (1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ)) := by
      refine Summable.of_norm_bounded hRsumm (fun j ↦ ?_)
      have hx : (0 : ℝ) ≤ (j : ℝ) + 2 + 1 / 2 := by positivity
      have hnorm : ‖((j : ℂ) + (2 : ℕ) + 1 / 2)‖ = (j : ℝ) + 2 + 1 / 2 := by
        have hc : ((j : ℂ) + (2 : ℕ) + 1 / 2)
            = ((((j : ℝ) + 2 + 1 / 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hx]
      calc ‖(1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ)‖
          = 1 / ((j : ℝ) + 2 + 1 / 2) ^ 2 := by
            rw [norm_div, norm_one, norm_pow, hnorm]
        _ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            apply pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h21 := (MetaMathlibExt.harmonic_nat_sub_half_values 2).2.1
    have hsum2 : (∑ j ∈ Finset.range 2, (1 / (2 * (j : ℂ) + 1) ^ 2 : ℂ))
        = 10 / 9 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hsplit21 : (∑' j : ℕ, ((1 / ((j : ℂ) + 1) ^ 2
        - 1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ)))
        = (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 : ℂ))
          - (∑' j : ℕ, (1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ)) :=
      hC1.tsum_sub hC52
    rw [hsplit21, hshift1, hsum2] at h21
    have h52 : (∑' j : ℕ, (1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ))
        = 3 * riemannZeta 2 - 40 / 9 := by
      linear_combination -h21
    have hC52'' : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ)) := by
      have heq : (fun j : ℕ ↦ (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ))
          = (fun j : ℕ ↦ (1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ)) := by
        funext j
        simp only [Nat.cast_ofNat]
      rw [heq]
      exact hC52
    have hgapval : (∑' j : ℕ, (1 / ((j : ℂ) + 2) ^ 2
        - 1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ))
        = -2 * riemannZeta 2 + 31 / 9 := by
      have hsub : (∑' j : ℕ, ((1 / ((j : ℂ) + 2) ^ 2
          - 1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ)))
          = (∑' j : ℕ, (1 / ((j : ℂ) + 2) ^ 2 : ℂ))
            - (∑' j : ℕ, (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ)) :=
        hC2.tsum_sub hC52''
      rw [hsub, hshift2]
      have h52' : (∑' j : ℕ, (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ))
          = 3 * riemannZeta 2 - 40 / 9 := by
        have hcong : (∑' j : ℕ, (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 : ℂ))
            = ∑' j : ℕ, (1 / ((j : ℂ) + (2 : ℕ) + 1 / 2) ^ 2 : ℂ) := by
          apply tsum_congr
          intro j
          simp only [Nat.cast_ofNat]
        rw [hcong]
        exact h52
      rw [h52']
      ring
    have hζ : riemannZeta (2 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide)]
      simpa using (Complex.hasSum_ofReal.mpr hasSum_zeta_two).tsum_eq
    rw [hdiff, hfactor, hgapval, hζ, hlog]
    push_cast
    ring
  have hconcl := hLHS.symm.trans (hmain.trans hRHS)
  exact Complex.ofReal_injective hconcl

end MathlibExtTest.Analysis.NorlundSeriesTsumCatalanMulHarmonicDivFourPowMulBinom
