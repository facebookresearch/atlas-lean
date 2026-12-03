/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SuperDeltaTStat
import Mathlib.Probability.Independence.InfinitePi

/-! Numerical and boundary checks for pooled super-delta statistics. -/

namespace DomainsTest.Biology.Omics.SuperDeltaTStat

open Domains.Biology.Omics.SuperDeltaTStat ProbabilityTheory ProbabilityTheory.PairedScores

private def groupA : Fin 2 → Fin 2 → ℝ := ![![3, 5], ![1, 1]]
private def groupB : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 0]]

-- Deltas (2,4) and (0,0) give pooled variance 1 and t = 3. The oracle is 4.
private theorem forward : pairT groupA groupB 0 1 = 3 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

private theorem oracle : oracleT groupA groupB 0 0 0 = 4 := by
  norm_num [oracleT, twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

private theorem reversed : pairT groupA groupB 1 0 = -3 := by rw [pairT_swap, forward]

private theorem diagonal : pairT groupA groupB 1 1 = 0 := by simp

private theorem shift_control (a b : Fin 2 → ℝ) :
    pairT (shift groupA a) (shift groupB b) 0 1 = 3 := by rw [pairT_shift, forward]

private theorem corrected :
    oracleT (shift groupA ![10, -7]) (shift groupB ![-2, 11]) ![10, -7] ![-2, 11] 0 = 4 := by
  rw [oracleT_shift]
  norm_num [twoSampleTStatistic, pooledVariance, groupA, groupB, Fin.sum_univ_two]

-- Zero variance despite a nonzero contrast. Zero is only a totalized value.
private theorem zero_variance : pairT (![![4, 4], ![1, 1]] : Fin 2 → Fin 2 → ℝ) groupB 0 1 = 0 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, groupB, Fin.sum_univ_two]

-- No residual degrees of freedom when each group has just one replicate.
private theorem two_singletons (x y : Fin 2 → Fin 1 → ℝ) : pairT x y 0 1 = 0 := by
  simp [pairT, twoSampleTStatistic, pooledVariance]

-- A singleton in just one group does *not* force a zero statistic (one residual d.f.).
private theorem one_singleton : pairT (![![3], ![0]] : Fin 2 → Fin 1 → ℝ)
    (![![-1, 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) 0 1 = 3 / Real.sqrt 3 := by
  norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, Fin.sum_univ_two]

private theorem exclude_self_and_repeats : referenceScores groupA groupB 0 [0, 1, 1] = [3] := by
  simp [referenceScores, forward]

-- Both panels yield the same tied scores. Removing the later duplicate must not move gene 1
-- behind gene 2: dropping one score by magnitude keeps the first, including its sign.
private theorem repeated_reference_at_cutoff :
    let A : Fin 3 → Fin 2 → ℝ := ![![3, 5], ![1, 1], ![7, 7]]
    let B : Fin 3 → Fin 2 → ℝ := fun _ _ => 0
    let scores := referenceScores A B 0
    scores [1, 2] = [3, -3] ∧ scores [1, 2, 1] = [3, -3] ∧
      foldTrimMedian 1 (scores [1, 2]) = some (3 * Real.sqrt 2) ∧
      foldTrimMedian 1 (scores [1, 2, 1]) = some (3 * Real.sqrt 2) := by
  intro A B scores
  have h₁ : pairT A B 0 1 = 3 := by
    norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, A, B, Fin.sum_univ_two]
  have h₂ : pairT A B 0 2 = -3 := by
    norm_num [pairT, delta, twoSampleTStatistic, pooledVariance, A, B, Fin.sum_univ_two]
  have clean : scores [1, 2] = [3, -3] := by norm_num [scores, referenceScores, h₁, h₂]
  have repeated : scores [1, 2, 1] = [3, -3] := by norm_num [scores, referenceScores, h₁, h₂]
  rw [clean, repeated]
  norm_num [foldTrimMedian, trimmedMedian, retainedScores, List.insertionSort_cons,
    List.orderedInsert_cons, List.take, mul_comm]

-- After dropping 9, the signed scores 1, 2, 6 have mean 3, not their median 2.
private theorem calibrated_mean : foldTrimMean 1 [1, 2, 6, 9] = some (3 * Real.sqrt 2) := by
  norm_num [foldTrimMean, trimmedMean, retainedScores, List.insertionSort_cons,
    List.orderedInsert_cons, List.take, mul_comm]

-- Empty group A: the totalized formulas can return nonzero numbers, not valid tests.
private theorem empty_group_nonzero :
    let A : Fin 2 → Fin 0 → ℝ := fun _ _ => 0
    let B : Fin 2 → Fin 3 → ℝ := ![![1, 1, 4], ![0, 0, 0]]
    pairT A B 0 1 ≠ 0 ∧ oracleT A B 0 0 0 ≠ 0 := by
  intro A B
  norm_num [pairT, oracleT, delta, twoSampleTStatistic, pooledVariance, A, B, Fin.sum_univ_three]

-- The covariance term matters: target and reference both vary but their difference is constant.
private theorem covariance_control :
    pooledVariance (delta (![![3, 5], ![1, 3]] : Fin 2 → Fin 2 → ℝ) 0 1) (delta groupB 0 1) = 0 := by
  norm_num [pooledVariance, delta, groupB, Fin.sum_univ_two]

-- Centering a constant effect of +1 on every gene removes the entire signal.
open MathlibExt.Probability.FiniteProbability in
private theorem centering_sign :
    (1 - sampleMean (![1, 1] : Fin 2 → ℝ)) - (0 - sampleMean (![0, 0] : Fin 2 → ℝ)) = 0 := by
  calc
    _ = (1 - 0) - sampleMean (fun j => (![1, 1] : Fin 2 → ℝ) j - (![0, 0] : Fin 2 → ℝ) j) :=
      centered_contrast (![1, 1] : Fin 2 → ℝ) ![0, 0] 0
    _ = 0 := by norm_num [sampleMean_eq_sum_div, Fin.sum_univ_two]

-- The leading scale away from equality is sqrt(s/(s+v)), not sqrt(v/(s+v)).
private theorem scale_orientation : Real.sqrt (4 / (4 + 5)) * (6 / (Real.sqrt 4 * 1)) = 2 := by
  calc
    _ = 6 / (Real.sqrt (4 + 5) * 1) := (nullReference_oracle_factor (s := 4) (by norm_num) 5 6 1).symm
    _ = 2 := by
      rw [show (4 : ℝ) + 5 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num

open MeasureTheory Filter MathlibExt.Probability.FiniteProbability
open scoped Topology

private abbrev SamplePath := (Bool × ℕ) → ℝ
private def groupMean (a b : ℝ) (p : Bool × ℕ) : ℝ := if p.1 then a else b
private noncomputable def sampleLaw (a b : ℝ) : Measure SamplePath :=
  Measure.infinitePi (fun p => gaussianReal (groupMean a b p) 1)
private instance (a b : ℝ) : IsProbabilityMeasure (sampleLaw a b) := by
  unfold sampleLaw
  infer_instance
private lemma coord_law (a b : ℝ) (p : Bool × ℕ) :
    HasLaw (fun w : SamplePath => w p) (gaussianReal (groupMean a b p) 1) (sampleLaw a b) :=
  ⟨(measurable_pi_apply p).aemeasurable, Measure.infinitePi_map_eval _ _⟩
private lemma coord_indep (a b : ℝ) (g : Bool) :
    Pairwise fun i j : ℕ => IndepFun (fun x : SamplePath => x (g,i)) (fun x => x (g,j))
      (sampleLaw a b) := by
  have h := iIndepFun_infinitePi (P := fun p => gaussianReal (groupMean a b p) 1)
    (X := fun _ => id) (fun _ => measurable_id)
  exact fun i j hij => h.indepFun (show (g,i) ≠ (g,j) from fun e => hij (congrArg Prod.snd e))

-- A fixed unit effect and independent Gaussian coordinates in both groups give an actual
-- probability model for the conditional ratio and median limits (not an assumed limit).
private theorem gaussian_ratio_witness :
    ∀ᵐ x ∂sampleLaw 1 0,
      let L (n : ℕ) (r : SamplePath) := pairOracleRatio
        (fun i : Fin n => x (true, i)) (fun i => r (true, i))
        (fun j : Fin n => x (false, j)) (fun j => r (false, j))
      (∀ᵐ r ∂sampleLaw 0 0, Tendsto (fun n => L n r) atTop (𝓝 (1 / Real.sqrt 2))) ∧
      ∀ med : ℕ → ℝ, (∀ n, IsMedian ((sampleLaw 0 0).map (L n)) (med n)) →
        Tendsto med atTop (𝓝 (1 / Real.sqrt 2)) := by
  have h := nullReference_relative_centers
    (fun i (x : SamplePath) => x (true, i)) (fun i x => x (false, i))
    (fun i (r : SamplePath) => r (true, i)) (fun i r => r (false, i))
    (μA := 1) (μB := 0) (μ₀ := 0) (v := 1) one_ne_zero one_ne_zero
    (fun i => coord_law 1 0 (true, i)) (fun i => coord_law 1 0 (false, i))
    (fun i => coord_law 0 0 (true, i)) (fun i => coord_law 0 0 (false, i))
    (coord_indep 1 0 true) (coord_indep 1 0 false) (coord_indep 0 0 true) (coord_indep 0 0 false)
    tendsto_id tendsto_id
  exact h.mono fun _ hx => ⟨hx.1, hx.2.1⟩

-- The two reference groups can use the very same non-Gaussian variable at every replicate.
private theorem shared_reference_numerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Integrable Z P) :
    (∫ ω, sampleMean (fun _ : Fin 2 => 3 - Z ω) - sampleMean (fun _ : Fin 1 => 1 - Z ω) ∂P) =
      sampleMean (fun _ : Fin 2 => (3 : ℝ)) - sampleMean (fun _ : Fin 1 => (1 : ℝ)) :=
  nullReference_mean_numerator (by decide) (by decide) _ _ (fun _ => hZ) (fun _ => hZ)
    (fun _ => rfl) (fun _ => rfl)

-- A vanishing oracle denominator totalizes the ratio even when the pair statistic is nonzero.
private theorem zero_oracle_ratio : pairOracleRatio (![4, 4] : Fin 2 → ℝ) ![1, 3]
    (![0, 0] : Fin 2 → ℝ) ![0, 0] = 0 := by
  norm_num [pairOracleRatio, twoSampleTStatistic, pooledVariance, Fin.sum_univ_two]

end DomainsTest.Biology.Omics.SuperDeltaTStat
