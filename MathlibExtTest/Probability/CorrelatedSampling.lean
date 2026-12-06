/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorrelatedSampling
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped unitInterval ENNReal
open MathlibExt.Probability.CorrelatedSampling
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

namespace MathlibExtTest.Probability.CorrelatedSampling

-- These equalities must be available through the public import, not just in the source module.
example (μ : Measure Bool) : iidSeed μ = Measure.infinitePi (fun _ : ℕ ↦ μ) := rfl

example : continuousSeed Bool =
    iidSeed ((PMF.uniformFintype Bool).toMeasure.prod (volume : Measure I)) := rfl

example (r : Ranking (Bool × Fin 2)) :
    rankingSeed (Bool × Fin 2) r = (Fintype.card (Ranking (Bool × Fin 2)) : ℝ≥0∞)⁻¹ := by
  simp only [rankingSeed, PMF.uniformFintype_apply]

-- The scan must skip index 0, then stop before index 2.
example : firstHit {n : ℕ | 0 < n} (fun n ↦ n) = some 1 := by
  exact firstHit_eq_some_iff.mpr ⟨1, Nat.zero_lt_one, fun n hn ↦ by
    change ¬0 < n
    omega, rfl⟩

-- A stream of height 1 is rejected even by a point mass: the inequality is strict.
example : continuousSample true (fun b : Bool ↦ if b then 0 else 1)
    (fun _ ↦ (false, (1 : I))) = true := by
  have h : firstHit (below (fun b : Bool ↦ if b then 0 else 1))
      (fun _ ↦ (false, (1 : I))) = none := by
    apply firstHit_eq_none_iff.mpr
    simp [mem_below]
  exact continuousSample_of_noHit true h

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def point : Bool → I := fun b ↦ if b then 0 else 1
private noncomputable def fair : Bool → I := fun _ ↦ half

private lemma sum_point : ∑ b, (point b : ℝ) = 1 := by
  simp [point]

private lemma sum_fair : ∑ b, (fair b : ℝ) = 1 := by
  norm_num [fair, half, Fintype.sum_bool]

private lemma tv_point_fair :
    tvDist (fun b ↦ (point b : ℝ)) (fun b ↦ (fair b : ℝ)) = 1 / 2 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, point, fair, half, Fintype.sum_bool]

example : ((continuousSeed Bool).map (continuousSample false fair) {true}).toReal = 1 / 2 := by
  exact continuousSeed_marginal false fair sum_fair true

example : (continuousSeed Bool {z | ∃ b ∈ below point ∩ below fair,
    firstHit (below point ∪ below fair) z = some b}).toReal = 1 / 3 := by
  rw [continuousSeed_firstHit_inter point fair sum_point sum_fair, tv_point_fair]
  norm_num

private def concentratedCounts : Bool → ℕ := fun b ↦ if b then 0 else 2
private def fairCounts : Bool → ℕ := fun _ ↦ 1

private lemma sum_concentratedCounts : ∑ b, concentratedCounts b = 2 := by
  simp [concentratedCounts]

private lemma sum_fairCounts : ∑ b, fairCounts b = 2 := by
  simp [fairCounts]

example : (true, (0 : Fin 2)) ∈ cells fairCounts := by
  rw [mem_cells]
  decide

example : (true, (1 : Fin 2)) ∉ cells fairCounts := by
  rw [mem_cells]
  decide

-- An external client can characterize the finite output under any chosen full ordering.
example (r : Ranking (Bool × Fin 2))
    (h : ∀ b : cells (L := 2) fairCounts, r (true, 0) ≤ r b.val) :
    finiteSample fairCounts (by decide) sum_fairCounts r = true := by
  let b : cells (L := 2) fairCounts := ⟨(true, 0), mem_cells.mpr (by decide)⟩
  have hs : (cells (L := 2) fairCounts).Nonempty := ⟨b.val, b.property⟩
  rw [finiteSample_eq_rankedFirst fairCounts _ sum_fairCounts r hs,
    (rankedFirst_eq_iff _ hs r b).2 h]

-- Different descriptions of the same counts agree pointwise on the same full ranking.
example (r : Ranking (Bool × Fin 2)) :
    finiteSample fairCounts (by decide) sum_fairCounts r =
      finiteSample (fun b : Bool ↦ if b then 1 else 1) (by decide) (by simp) r := by
  have h : (fun b : Bool ↦ if b then 1 else 1) = fairCounts := by
    funext b
    simp [fairCounts]
  have agrees (c : Bool → ℕ) (hc : ∑ b, c b = 2) (he : c = fairCounts) :
      finiteSample fairCounts (by decide) sum_fairCounts r = finiteSample c (by decide) hc r := by
    subst c
    rfl
  exact agrees _ _ h

example : ((rankingSeed (Bool × Fin 2)).map
    (finiteSample fairCounts (by decide) sum_fairCounts) true).toReal = 1 / 2 := by
  rw [finiteSeed_marginal]
  norm_num [fairCounts]

private lemma concentrated_sample (r : Ranking (Bool × Fin 2)) :
    finiteSample concentratedCounts (by decide) sum_concentratedCounts r = false := by
  have h := finiteSample_count_pos concentratedCounts (L := 2) (by decide) sum_concentratedCounts r
  cases he : finiteSample concentratedCounts (by decide) sum_concentratedCounts r
  · rfl
  · rw [he] at h
    simp [concentratedCounts] at h

-- Here disagreement is exactly 1/2, strictly below the general bound 2/3.
example :
    ((rankingSeed (Bool × Fin 2)).toOuterMeasure {r |
      finiteSample concentratedCounts (by decide) sum_concentratedCounts r ≠
        finiteSample fairCounts (by decide) sum_fairCounts r}).toReal = 1 / 2 := by
  have he : {r : Ranking (Bool × Fin 2) |
      finiteSample concentratedCounts (by decide) sum_concentratedCounts r ≠
        finiteSample fairCounts (by decide) sum_fairCounts r} =
      finiteSample fairCounts (by decide) sum_fairCounts ⁻¹' ({true} : Set Bool) := by
    ext r
    simp only [mem_ofPred_eq, concentrated_sample, mem_preimage, mem_singleton_iff]
    cases finiteSample fairCounts (by decide) sum_fairCounts r <;> decide
  rw [he, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, finiteSeed_marginal]
  norm_num [fairCounts]

end MathlibExtTest.Probability.CorrelatedSampling
