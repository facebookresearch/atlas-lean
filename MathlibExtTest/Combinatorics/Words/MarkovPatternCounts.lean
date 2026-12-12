/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MarkovPatternCounts.Survival
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Worked formal series and finite-word pattern counts -/

open PowerSeries Matrix
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
open MathlibExt.Combinatorics.Words.MarkovPatternCounts

private def hh : Fin 2 → Bool := ![false, false]
private def ht : Fin 2 → Bool := ![false, true]
private noncomputable def marginal : Bool → ℝ := fun b => if b then 1 / 3 else 2 / 3
private noncomputable def transition : Bool → Bool → ℝ :=
  fun a b => if a then 1 / 2 else if b then 1 / 4 else 3 / 4

-- Adjacent starts both count even though the two copies share a letter.
example : occurrences hh (![false, false, false] : Fin 3 → Bool) = 2 := by decide

-- The full overlap contributes the empty product; the one-letter overlap contributes 1/2.
example : constantCoeff ((markovAutocorrelation (fun _ _ => 1 / 2) hh : Polynomial ℝ) :
      PowerSeries ℝ) = 1 ∧
    (markovAutocorrelation (fun _ _ => 1 / 2) hh).coeff 1 = 1 / 2 := by
  refine ⟨autocorrelation_constant _ _, ?_⟩
  have h : autocorrSet hh = {1, 2} := by decide
  calc
    (markovAutocorrelation (fun _ _ => 1 / 2) hh).coeff 1 =
        (Polynomial.monomial 1 (1 / 2) + Polynomial.monomial 0 1 : Polynomial ℝ).coeff 1 := by
      rw [markovAutocorrelation, h, Finset.sum_pair (by decide)]
      congr 2
      norm_num [Fin.prod_univ_one]
    _ = 1 / 2 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      norm_num [Finsupp.single_apply]

-- Reversing the two endpoints in this asymmetric chain would give -1/8, not -1/4.
example : coeff 0 (correction marginal transition ht) = -(1 / 4 : ℝ) := by
  norm_num [correction, centered, stationaryRows, marginal, transition, ht]

-- Independent transitions make the entire correction series vanish, not just its constant.
example : correction marginal (fun _ b => marginal b) ht = 0 :=
  correction_bernoulli marginal (fun _ b => marginal b) ht rfl

-- The first end at length two is the pattern's own Markov mass, not a product of marginals.
example : coeff 2 (firstEndSeries marginal transition ht) = 1 / 6 := by
  rw [coeff_firstEnd_at_length marginal transition ht]
  norm_num [markovProb, marginal, transition, ht, Fin.prod_univ_one]

-- The normalized inverse formulas agree with the deterministic one-letter renewal.
example : (X : PowerSeries ℝ) = X * invOne (denominator 1 0 X) ∧
    (X : PowerSeries ℝ) = 1 + (X - 1) * invOne (denominator 1 0 X) ∧
    (1 : PowerSeries ℝ) = invOne (denominator 1 0 X) ∧
    (1 : PowerSeries ℝ) = (1 - X) * invOne (1 - X) := by
  have hg : (1 - X : PowerSeries ℝ) * geom 1 = 1 := by simpa using one_sub_mul_geom (1 : ℝ)
  have hk : allReturns 1 0 X = geom (1 : ℝ) := by
    rw [sub_mul, one_mul] at hg
    simpa [allReturns] using (sub_eq_iff_eq_add.mp hg).symm
  apply solve_renewal 1 0 X X X 1 1 (by simp) (by simp)
  · rw [hk]
  · rw [hk, hg]
  · rw [one_mul]
  · rw [one_mul]

private noncomputable def deterministicCounts (n : ℕ) : PowerSeries ℝ := X ^ n

-- Positive marking excludes the empty-text term, which remains in the full series.
example : positiveCounts deterministicCounts = X * C (X : PowerSeries ℝ) * invOne
      (1 - X * C (X : PowerSeries ℝ)) ∧
    allCounts deterministicCounts = 1 + X * C (X : PowerSeries ℝ) * invOne
      (1 - X * C (X : PowerSeries ℝ)) := by
  have h := marked_counts deterministicCounts X X 1 (fun r hr => by
    simp only [deterministicCounts, mul_one]
    rw [← pow_succ', Nat.sub_add_cancel hr])
  simpa [deterministicCounts] using h

private theorem unit_gap_one :
    coeff 1 (gapSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())) = 1 := by
  have hm : matchAt (fun _ : Fin 2 => ()) (default : Fin 3 → Unit) 0 ∧
      matchAt (fun _ : Fin 2 => ()) (default : Fin 3 → Unit) 1 ∧
      occurrences (fun _ : Fin 2 => ()) (default : Fin 3 → Unit) = 2 := by
    unfold matchAt
    decide
  simp [gapSeries, wordMass, hm, markovProb]

-- The actual gap starts after the initial copy and can be as short as one appended letter.
example : coeff 0 (gapSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())) = 0 ∧
    coeff 1 (gapSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())) = 1 :=
  ⟨by simp [gapSeries], unit_gap_one⟩

private theorem unit_stationary : IsStationaryChain (fun _ : Unit => 1) (fun _ _ => 1) := by
  constructor <;> simp [Matrix.mem_rowStochastic_iff_sum]

-- On the same chain one extra letter forces another overlapping hit, so survival must drop to 0.
example : coeff 1 (gapSurvivalSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())) = 0 := by
  let U := gapSurvivalSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())
  let M := gapSeries (fun _ : Unit => 1) (fun _ _ => 1) (fun _ : Fin 2 => ())
  have h : U * (1 - X) = 1 - M :=
    gap_survival_relation unit_stationary _ (by simp [markovProb])
  have h₀ := congrArg constantCoeff h
  have hc : coeff 0 U = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply, M, gapSeries] using h₀
  have h₁ := congrArg (coeff 1) h
  rw [mul_comm U, sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul, hc,
    show coeff 1 M = 1 from unit_gap_one, coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h₁
  linarith only [h₁]

-- The event with a positive count has no coefficient below the pattern length.
example : coeff 1 (countSeries marginal transition ht 1) = 0 :=
  count_before_length marginal transition ht (by decide) (by decide)
