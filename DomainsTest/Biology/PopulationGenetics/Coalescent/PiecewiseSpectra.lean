/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # Checks for attainable coalescence spectra and their boundary conventions -/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
open VariableSFS Finset

-- The tests deliberately export no API.
set_option linter.privateModule false

noncomputable section

-- At factor one half, reversing the epoch sizes 1 and 2 leaves c₂ at 3/2 but changes c₃ and c₄.
-- The decreasing history has a negative size jump.
private def twoEpochs (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : PiecewiseHistory 2 :=
  ofFactors (fun _ => 1 / 2) (fun j => if j = 0 then a else b)
    (fun _ _ => by constructor <;> norm_num) (fun j _ => by split <;> assumption)

private lemma twoEpochs_mean (a b : ℝ) (ha hb) (m : ℕ) (hm : 2 ≤ m) :
    firstCoalMean (twoEpochs a b ha hb).sizeFn m =
      a / (m.choose 2) * (1 - (1 / 2) ^ m.choose 2) +
        b / (m.choose 2) * (1 / 2) ^ m.choose 2 := by
  have f : epochFactor (twoEpochs a b ha hb) 0 = 1 / 2 :=
    epochFactor_ofFactors _ _ _ _ (by decide)
  have last : epochFactor (twoEpochs a b ha hb) 1 = 0 := rfl
  rw [firstCoalMean_eq_epochSum _ (by decide) hm]
  simp [epochSum, sum_range_succ, f, last, (Nat.choose_pos hm).ne',
    show (twoEpochs a b ha hb).size 0 = a by rfl, show (twoEpochs a b ha hb).size 1 = b by rfl]

private lemma increasing : coalVector 4 (twoEpochs 1 2 (by norm_num) (by norm_num)).sizeFn =
    (![3 / 2, 3 / 8, 65 / 384] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [coalVector, twoEpochs_mean, Nat.choose]

example : coalVector 4 (twoEpochs 2 1 (by norm_num) (by norm_num)).sizeFn =
    (![3 / 2, 5 / 8, 127 / 384] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [coalVector, twoEpochs_mean, Nat.choose]

-- The occupation integral is independently defined, not a synonym for the matrix product.
example : occupationSpectrum 4 (twoEpochs 1 2 (by norm_num) (by norm_num)).sizeFn =
    (![1289 / 480, 511 / 320, 569 / 480] : Fin 3 → ℝ) := by
  rw [occupationSpectrum_eq (by decide), increasing, sfsMatrix_four]
  norm_num

-- Interior wedge points on opposite sides of the one-epoch ray; neither boundary is feasible.
example : (![2, 3 / 2] : Fin 2 → ℝ) ∈ coalSet 3 2 ∧
    (![2, 1 / 5] : Fin 2 → ℝ) ∈ coalSet 3 2 ∧
    (![2, 2] : Fin 2 → ℝ) ∉ coalSet 3 2 ∧ (![2, 0] : Fin 2 → ℝ) ∉ coalSet 3 2 := by
  rw [coalSet_three le_rfl]
  norm_num

-- Normalizing the coalescence ray is different from normalizing the spectrum ray.
example : normalize (![1, 1 / 3, 1 / 6] : Fin 3 → ℝ) = ![2 / 3, 2 / 9, 1 / 9] ∧
    normalize '' spectrumSet 4 1 = {(![6 / 11, 3 / 11, 2 / 11] : Fin 3 → ℝ)} := by
  refine ⟨?_, normalized_spectrum_four_one⟩
  ext i
  fin_cases i <;>
    norm_num [Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.normalize,
      Fin.sum_univ_succ]

open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open KingmanBlockCounting

-- Unit size has unit pair intensity and integrable pair survival, so the analytic domain
-- is inhabited independently of any statement about representation of general spectra.
example : Admissible (fun _ => 1) := by
  refine ⟨fun _ _ => one_pos, fun _ _ => intervalIntegrable_const, ?_⟩
  simpa [cumRate] using exp_neg_integrableOn_Ioi 0 (b := 1) one_pos

-- The physical class count and the compact spectrum coordinate differ by one. This checks
-- the occupation integral independently of the coefficient-side representation.
example (η : ℝ → ℝ) (n : ℕ) (i : Fin (n - 1)) : occupationSpectrum n η i =
    variableSFS 2 n (fun k => ∫ t in Set.Ioi (0 : ℝ), tavareProb n k (cumRate η t))
      (i.val + 1) := rfl

-- Compare the actual compact tuple entry with the full-state, masked coefficient and with
-- the original compact kernel sum: the second equality needs reindexing and reassociation.
example (n : ℕ) (i m : Fin (n - 1)) :
    sfsMatrix n i m = (∑ k : Fin (n + 1), if 2 ≤ k.val then sfsKernel n (i.val + 1) k *
      (blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) k) else 0) ∧
    sfsMatrix n i m = ∑ j : Fin (n - 1), sfsKernel n (i.val + 1) (j.val + 2) *
      blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) (lineageIndex j) :=
  ⟨rfl, classWeight_eq_shifted n (i.val + 1) (lineageIndex m)⟩

example : classWeight 4 3 (lineageIndex (1 : Fin 3)) = -2 := by
  rw [classWeight_eq_shifted]
  norm_num [Fin.sum_univ_succ, sfsKernel, lineageIndex, blockCountingRightEigen,
    blockCountingLeftEigen, Nat.choose, Nat.ascFactorial, Nat.descFactorial, Nat.factorial,
    Fin.last]

-- Neither padding state contributes even when it has a nonzero input value.
example : (∑ s : Fin 5, if 2 ≤ s.val then (s.val : ℝ) + 10 else 0) = 39 := by
  rw [sum_masked_eq_shifted 4 (fun s => (s.val : ℝ) + 10)]
  norm_num [Fin.sum_univ_succ, lineageIndex]

-- The epoch polynomial uses its supplied final factor; the infinite-epoch zero convention
-- is a condition on histories, not an override in this function.
example : epochSum 1 1 (fun _ => 1 / 2) (fun _ => 6) = 3 ∧
    epochSum 1 0 (fun _ => 1 / 2) (fun _ => 6) = 0 := by norm_num [epochSum]

-- The homogeneous coordinates have no base point at [1:0] after the common factor is
-- canceled; the two ends and the distinguished point are three different vectors.
example : monomialLift 4 1 0 = (![1, 0, 0] : Fin 3 → ℂ) ∧
    monomialLift 4 0 1 = (![0, 0, 1 / 6] : Fin 3 → ℂ) ∧
    monomialLift 4 1 1 = (![1, 1 / 3, 1 / 6] : Fin 3 → ℂ) := by
  constructor
  · ext i; fin_cases i <;> norm_num [monomialLift, Nat.choose]
  constructor <;> ext i <;> fin_cases i <;> norm_num [monomialLift, Nat.choose]

example (s t : ℂ) : monomialLift 2 s t 0 = 1 := by norm_num [monomialLift, Nat.choose]
