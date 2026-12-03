/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Sprime
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.PopulationGenetics.Sprime

open Domains.Biology.PopulationGenetics.Sprime

private theorem increasingPositions {V : ℕ} (gap : ℕ) :
    Monotone (fun (a : Fin V) => a.val * gap) :=
  fun _ _ h => Nat.mul_le_mul_right gap h

private theorem zeroFrequency {V : ℕ} (_a : Fin V) : (0 : ℝ) ∈ Set.Icc 0 (1 / 100) := by
  norm_num [Set.mem_Icc]

private theorem ratePositive {V : ℕ} (a b : Fin V) (_ : a < b) : (0 : ℝ) < 1 / 100 := by
  norm_num

private theorem exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  rw [Real.exp_lt_one_iff]
  norm_num

-- Expand the finite table on concrete inputs; all subsequent arithmetic is on real edge scores.
local macro "expand_sprime" : tactic =>
  `(tactic|
    norm_num [maxSegmentScore, Fin.foldl_succ, Fin.sum_univ_succ, Vector.getElem_set,
      Fin.val_cast, Fin.val_castLE, sub_ne_zero.mpr exp_neg_one_lt_one.ne.symm])

-- No retained alleles, and no possible transitions for a singleton.
example : maxSegmentScore (V := 0) (N := 0) (fun _ => 0) (fun _ _ => 0) (fun _ => 0)
    (fun _ _ => 1 / 100) monotone_const zeroFrequency ratePositive = 0 := by
  expand_sprime

example : maxSegmentScore (V := 1) (N := 1) (fun _ => 0) (fun _ _ => 2) (fun _ => 0)
    (fun _ _ => 1 / 100) monotone_const zeroFrequency ratePositive = 0 := by
  expand_sprime

-- Just outside the window, matching nonzero doses cannot contribute.
example : maxSegmentScore (V := 2) (N := 1) (fun a => a.val * 9) (fun _ _ => 1) (fun _ => 0)
    (fun _ _ => 1 / 100) (increasingPositions 9) zeroFrequency ratePositive = 0 := by
  expand_sprime

example : maxSegmentScore (V := 2) (N := 1) (fun a => a.val * 20001) (fun _ _ => 1) (fun _ => 0)
    (fun _ _ => 1 / 100) (increasingPositions 20001) zeroFrequency ratePositive = 0 := by
  expand_sprime

-- Both alleles have positive total dose, but their carriers are disjoint.
example : maxSegmentScore (V := 2) (N := 2) (fun a => a.val * 10) ![![1, 0], ![0, 1]]
    (fun _ => 0) (fun _ _ => 1 / 100) (increasingPositions 10) zeroFrequency ratePositive = 0 := by
  expand_sprime

example : maxSegmentScore (V := 2) (N := 0) (fun a => a.val * 10) (fun _ _ => 0) (fun _ => 0)
    (fun _ _ => 1 / 100) (increasingPositions 10) zeroFrequency ratePositive = 0 := by
  expand_sprime

-- At 10 bp and the default normalization rate, identical doses give exactly 6000.
-- The first allele has nonzero frequency, but only the second allele sets the weight.
example : maxSegmentScore (V := 2) (N := 1) (fun a => a.val * 10) (fun _ _ => 1)
    (fun a => if a = 0 then 1 / 100 else 0) (fun _ _ => 1 / 100) (increasingPositions 10)
    (by intro a; split <;> norm_num [Set.mem_Icc]) ratePositive = 6000 := by
  expand_sprime

-- At 20 kb, the pair is still admissible; the upper retained frequency gets weight 4/5.
example : maxSegmentScore (V := 2) (N := 1) (fun a => a.val * 20000) (fun _ _ => 2)
    (fun a => if a = 0 then 0 else 1 / 100) (fun _ _ => 1 / 100) (increasingPositions 20000)
    (by intro a; split <;> norm_num [Set.mem_Icc]) ratePositive = 4800 := by
  expand_sprime

-- Here D = 1 and the two totals are 5 and 6. In particular a negative individual dosage
-- difference must contribute 1, and n must be 5 rather than 6.
example : maxSegmentScore (V := 2) (N := 3) (fun a => a.val * 10)
    ![![1, 2], ![2, 2], ![2, 2]] (fun _ => 0) (fun _ _ => 1 / 100)
    (increasingPositions 10) zeroFrequency ratePositive = 1000 := by
  expand_sprime

-- Exhaust the increasing subsequences of four alleles. Singlet scores are all zero; then
-- list the six two-allele paths, four three-allele paths, and the single four-allele path.
-- The best path skips index 1 and adds the two positive edges 0 → 2 → 3.
example : maxSegmentScore (V := 4) (N := 1) (fun a => a.val * 10) (fun _ => ![1, 2, 1, 1])
    (fun _ => 0) (fun _ _ => 1 / 100) (increasingPositions 10) zeroFrequency ratePositive =
    ([0, -19000, 6000, 6000, -19000, -19000, 6000, -38000, -38000, 12000, -13000, -32000] :
      List ℝ).foldl max 0 := by
  expand_sprime
  change max (max (6000 : ℝ) (-19000)) (max 6000 (-19000) + 6000) = 12000
  norm_num

-- The final endpoint has only negative incoming scores, so the statistic must keep the
-- earlier maximum rather than returning the final table entry.
example : maxSegmentScore (V := 3) (N := 1) (fun a => a.val * 10) (fun _ => ![1, 1, 2])
    (fun _ => 0) (fun _ _ => 1 / 100) (increasingPositions 10) zeroFrequency ratePositive = 6000 := by
  expand_sprime
  change max (6000 : ℝ) (max 0 (6000 + -19000)) = 6000
  norm_num

-- The two positive within-block edges cannot be concatenated through a forbidden gap.
example : maxSegmentScore (V := 4) (N := 1) (fun a => a.val * 10 + a.val / 2 * 20001)
    (fun _ _ => 1) (fun _ => 0) (fun _ _ => 1 / 100)
    (by
      intro a b h
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ (Nat.div_le_div_right h)))
    zeroFrequency ratePositive = 6000 := by
  expand_sprime

-- A client supplies ordered genotypes and its local rate; a pair-specific rate of 1/200
-- uses exp(-2), not the 1/100 normalization used in the other fixtures.
example : maxSegmentScore (V := 2) (N := 1) (fun a => a.val * 42) (fun _ _ => 1)
    (fun _ => 0) (fun a b => if a < b then 1 / 200 else 1 / 100)
    (increasingPositions 42) zeroFrequency (by intro a b h; norm_num [h]) =
    6000 * ((1 - Real.exp (-2)) / (1 - Real.exp (-1))) := by
  expand_sprime
  have h₂ : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr : 0 ≤ 6000 * ((1 - Real.exp (-2)) / (1 - Real.exp (-1))) :=
    mul_nonneg (by norm_num)
      (div_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr exp_neg_one_lt_one.le))
  change max (0 : ℝ) (6000 * ((1 - Real.exp (-2)) / (1 - Real.exp (-1)))) = _
  exact max_eq_right hr

end DomainsTest.Biology.PopulationGenetics.Sprime
