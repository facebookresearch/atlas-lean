/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ClonalGrowthRate

/-! Numerical examples and controls for growth estimates. All counts and times are illustrative. -/

namespace DomainsTest.Biology.CancerGenomics.ClonalGrowthRate

open MathlibExt.Analysis.ODE.ExponentialGrowth (expGrowthPath)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)
open Domains.Biology.CancerGenomics.ClonalGrowthRate MathlibExt.Probability.FiniteProbability
open MathlibExt.Biology.CancerGenomics.CancerCellFraction MathlibExt.Biology.CancerGenomics.Absolute

-- A pure diploid sample with one alternate read in four gives CCF 1/2, hence 30 cells.
private theorem ccfToAbsoluteSize : cloneSize (ccfMLE 1 2 4 1) 12 5 = 30 := by
  norm_num [cloneSize, ccfMLE, somaticAF, mixCopy]

-- The fraction doubles, yet the estimated absolute size halves (20 to 10).
private theorem decliningDespiteRisingFraction :
    twoPointRate 0 2 (cloneSize (1 / 4) 16 5) (cloneSize (1 / 2) 4 5) < 0 := by
  apply (twoPointRate_neg_iff (by norm_num) (by norm_num [cloneSize]) (by norm_num [cloneSize])).2
  norm_num [cloneSize]

-- Reversing the visits does not change recovery of a nonzero, negative rate.
private theorem noiselessDecline :
    twoPointRate 5 2 (expGrowthPath 7 (-3) 5) (expGrowthPath 7 (-3) 2) = -3 :=
  twoPointRate_expGrowthPath (by norm_num) (by norm_num) _

-- Holding the density fixed while changing the volume changes the sizes but not the rate.
private theorem fixedVolumeRate :
    twoPointRate 1 3 (cloneSize (1 / 8) 8 5) (cloneSize (1 / 2) 8 5) = Real.log 2 := by
  rw [twoPointRate_volume_invariant (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.log_pow 2 2
  norm_num [twoPointRate, hfour]

-- The common count per volume falls from 8 to 4. The first clone holds its size, while the
-- second halves: the difference of the rates is still log 2 per unit time.
private theorem rateDifference : twoPointRate 0 1 (cloneSize (1 / 4) 8 5) (cloneSize (1 / 2) 4 5) -
    twoPointRate 0 1 (cloneSize (1 / 4) 8 5) (cloneSize (1 / 4) 4 5) = Real.log 2 := by
  rw [twoPointRate_sub_eq_fractionRatio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [twoPointRate]

-- Nonaffine log sizes on an irregular grid: the three-point OLS slope is 19/14, whereas
-- an endpoints-only calculation would give 4/3.
private theorem irregularGridSlope :
    logLinearRate ![0, 1, 3] ![1, Real.exp 1, Real.exp 4] = 19 / 14 := by
  norm_num [logLinearRate, olsSlope, sxy, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- The OLS volume theorem also applies to fractions and densities that vary across visits.
private theorem irregularGridVolume :
    logLinearRate ![0, 1, 3] (fun i => cloneSize (![1 / 2, 1 / 4, 1] i) (![2, 8, 16] i) 5) =
      logLinearRate ![0, 1, 3] ![1, 2, 16] := by
  rw [logLinearRate_volume_invariant _ (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by norm_num)]
  congr 1
  funext i
  fin_cases i <;> norm_num

-- Two visits give the same nonzero log secant, without assuming a model for the data.
private theorem twoVisitFit : logLinearRate ![1, 3] ![Real.exp 1, Real.exp 7] = 3 := by
  rw [logLinearRate_pair]
  norm_num [twoPointRate]

-- Identical times destroy identifiability, even for distinct observations.
private theorem repeatedTime : twoPointRate 3 3 2 8 = 0 := by simp [twoPointRate]

private theorem repeatedPairFit : logLinearRate ![3, 3] ![2, 8] = 0 := by
  rw [logLinearRate_pair]
  norm_num [twoPointRate]

private theorem reverseZeroRate : twoPointRate 5 2 7 7 = 0 :=
  (twoPointRate_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)).2 rfl

private theorem repeatedTimesFit : logLinearRate ![3, 3, 3] ![1, Real.exp 1, Real.exp 4] = 0 := by
  norm_num [logLinearRate, olsSlope, sxy, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- Zero volume can erase a strictly positive rate entirely.
private theorem zeroVolume : twoPointRate 0 1 (cloneSize (1 / 2) 2 0) (cloneSize 1 2 0) = 0 ∧
    0 < twoPointRate 0 1 1 2 := by
  constructor
  · norm_num [twoPointRate, cloneSize]
  · exact (twoPointRate_pos_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

-- With negative volume the computed sizes are negative, yet Lean's total log sees their
-- magnitudes and reports positive growth even though the signed sizes decrease.
private theorem negativeVolume : cloneSize 1 2 (-1) < cloneSize (1 / 2) 2 (-1) ∧
    0 < twoPointRate 0 1 (cloneSize (1 / 2) 2 (-1)) (cloneSize 1 2 (-1)) := by
  norm_num [cloneSize, twoPointRate, Real.log_neg_eq_log, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

-- A zero fraction gives zero size, outside the log model. Increasing from zero to a positive
-- size below one even makes the totalized slope negative.
private theorem zeroFraction : cloneSize 0 1 1 = 0 ∧
    twoPointRate 0 1 (cloneSize 0 1 1) (cloneSize (1 / 2) 1 1) < 0 := by
  norm_num [cloneSize, twoPointRate, Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)]

-- On three distinct visits, an exactly declining trajectory identifies both slope and intercept.
private theorem noiselessSerialFit :
    logLinearRate ![1, 2, 4] (fun i => expGrowthPath 7 (-2) (![1, 2, 4] i)) = -2 ∧
    Real.exp (olsIntercept ![1, 2, 4] (fun i => Real.log (expGrowthPath 7 (-2) (![1, 2, 4] i))))
      = 7 := by
  have ht : ∃ i j, (![1, 2, 4] : Fin 3 → ℝ) i ≠ ![1, 2, 4] j := ⟨0, 1, by norm_num⟩
  exact ⟨logLinearRate_expGrowthPath ht (by norm_num) _,
    exp_olsIntercept_expGrowthPath ht (by norm_num) _⟩

-- Known rates log 2 and -log 2 double or halve an initial population of six in one time unit.
private theorem doublingAndHalving :
    expGrowthPath 6 (Real.log 2) 1 = 12 ∧ expGrowthPath 6 (-Real.log 2) 1 = 3 := by
  norm_num [expGrowthPath, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem negativeRateTime : factorTwoTime (-Real.log 2) = 1 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [factorTwoTime, halfLife, abs_of_pos h, h.ne']

private theorem baselineSize : backExtrapolatedSize 8 (Real.log 2) 1 = 4 := by
  norm_num [backExtrapolatedSize, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- A horizontal best fit to log sizes (0, 3, 0) has RSS = 6 and S_tt = 2, so its SE is √3.
private theorem residualStandardError :
    logRateStdError ![0, 1, 2] ![1, Real.exp 3, 1] = some (Real.sqrt 3) := by
  have hpos : ∀ i : Fin 3, 0 < (![1, Real.exp 3, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [Real.exp_pos]
  norm_num [logRateStdError, hpos, rssLine, olsIntercept, olsSlope, sxy, sampleMean_eq_sum_div,
    Fin.sum_univ_three]

-- Two visits determine a slope, but there is no residual degree of freedom for a standard error.
private theorem twoVisitStandardError : logRateStdError ![0, 1] ![1, Real.exp 1] = none := by
  simp [logRateStdError]

-- An unchanged absolute size can hide a doubling of the fraction.
private theorem stableSize :
    twoPointRate 1 3 (cloneSize (1 / 4) 8 5) (cloneSize (1 / 2) 4 5) = 0 := by
  apply (twoPointRate_eq_zero_iff (by norm_num) (by norm_num [cloneSize])
    (by norm_num [cloneSize])).2
  norm_num [cloneSize]

-- Two clones exchange shares over three visits. The common counts fluctuate independently of
-- those shares. Their rate difference uses only the ratio (1/4, 1, 4).
private theorem serialRateDifference :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let c : Fin 3 → ℝ := ![1 / 8, 1 / 4, 1 / 2]
    let d : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 8]
    let A : Fin 3 → ℝ := ![8, 1, 32]
    logLinearRate t (fun i => cloneSize (c i) (A i) 5) -
      logLinearRate t (fun i => cloneSize (d i) (A i) 5) = Real.log 4 := by
  dsimp only
  rw [logLinearRate_sub_eq_fractionRatio _ (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by norm_num)]
  have hlog : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  norm_num [logLinearRate, olsSlope, sxy, sampleMean_eq_sum_div, Fin.sum_univ_three, hlog]

-- A missing middle clone gives no log-size SE despite the distinct visit times.
private theorem missingSizeStandardError : logRateStdError ![0, 1, 2] ![1, 0, 1] = none := by
  have h : ¬ ∀ i : Fin 3, 0 < (![1, 0, 1] : Fin 3 → ℝ) i := fun h => by
    simpa using h 1
  simp [logRateStdError, h]

-- Two corrected fractions (1/2, 1) give sizes (1/2, 1) at times (1, 2). The distinct,
-- constant posterior draw (1/4, 1/4) instead gives rate 0 and initial size 1/4.
private theorem twoVisitComposite :
    let t := OrderEmbedding.ofStrictMono (![1, 2] : Fin 2 → ℝ)
      (Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; norm_num))
    let out := clonalGrowthFromSerialCCF t (fun _ => 1) (fun _ => 2) (fun _ => 4) ![1, 2]
      (fun _ => 1) 1 (PMF.pure fun _ => 1 / 4)
    out.1.sizes 0 = 1 / 2 ∧ out.1.sizes 1 = 1 ∧ out.1.rate = Real.log 2 ∧
      out.1.standardError = none ∧ out.1.initialSize = 1 / 4 ∧ out.1.factorTwo = some 1 ∧
      out.1.trajectory 3 = 2 ∧ out.2 = PMF.pure (0, 1 / 4) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have htwo := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  have he : Real.exp (Real.log 2 * 3) = 8 := by
    rw [show Real.log 2 * 3 = (3 : ℕ) * Real.log 2 by ring, Real.exp_nat_mul, htwo]
    norm_num
  norm_num [clonalGrowthFromSerialCCF, OrderEmbedding.ofStrictMono, ccfMLE, somaticAF,
    mixCopy, cloneSize, twoPointRate, logRateStdError, backExtrapolatedSize, factorTwoTime,
    halfLife, expGrowthPath, hhalf, htwo, Real.exp_neg, abs_of_pos hl, hl.ne', PMF.pure_map, he]

-- On the irregular grid (1, 2, 4), log sizes (0, 1, 4) have OLS slope 19/14, not the
-- endpoint secant 4/3. Here RSS = 1/14 and S_tt = 14/3, so the squared slope SE is 3/196.
private theorem threeVisitComposite :
    let t := OrderEmbedding.ofStrictMono (![1, 2, 4] : Fin 3 → ℝ)
      (Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num))
    let fit := (clonalGrowthFromSerialCCF t (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (fun _ => 1) ![1, Real.exp 1, Real.exp 4] 1 (PMF.pure fun _ => 1)).1
    fit.rate = 19 / 14 ∧ fit.standardError = some (Real.sqrt (3 / 196)) ∧
      fit.initialSize = Real.exp (-(19 / 14)) := by
  have hp : ∀ i : Fin 3, 0 < (![1, Real.exp 1, Real.exp 4] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [Real.exp_pos]
  change logLinearRate (![1, 2, 4] : Fin 3 → ℝ) _ = _ ∧
    logRateStdError (![1, 2, 4] : Fin 3 → ℝ) _ = _ ∧
    backExtrapolatedSize _ (logLinearRate (![1, 2, 4] : Fin 3 → ℝ) _) 1 = _
  norm_num [logLinearRate, ccfMLE, somaticAF, mixCopy, cloneSize, logRateStdError, hp,
    backExtrapolatedSize, olsSlope, olsIntercept, rssLine, sxy, sampleMean_eq_sum_div,
    Fin.sum_univ_three]

-- With a decreasing pair of times, the same fitted log line still has positive slope three.
private theorem reversedPairFit : logLinearRate ![3, 1] ![Real.exp 7, Real.exp 1] = 3 := by
  rw [logLinearRate_pair]
  norm_num [twoPointRate]

-- At zero fitted rate there is no factor-two time; the trajectory stays at the observed size.
private theorem constantComposite :
    let t := OrderEmbedding.ofStrictMono (![1, 2] : Fin 2 → ℝ)
      (Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; norm_num))
    let fit := (clonalGrowthFromSerialCCF t (fun _ => 1) (fun _ => 2) (fun _ => 4)
      (fun _ => 1) (fun _ => 8) 5 (PMF.pure fun _ => 1 / 2)).1
    fit.rate = 0 ∧ fit.initialSize = 20 ∧ fit.factorTwo = none ∧ fit.trajectory 4 = 20 := by
  norm_num [clonalGrowthFromSerialCCF, OrderEmbedding.ofStrictMono, ccfMLE, somaticAF, mixCopy,
    cloneSize, twoPointRate, backExtrapolatedSize, expGrowthPath]

end DomainsTest.Biology.CancerGenomics.ClonalGrowthRate
