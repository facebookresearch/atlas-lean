/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.TwoValued

/-! # Tests for shared-tree indicators and their normalization -/

public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBD

-- Adding left and right can cross the inclusive threshold when neither side alone reaches it.
/-- The inclusive width threshold distinguishes the two events. -/
theorem inclusive_spanning_not_right : ¬ Extent.right.detects 3 1 2 ∧
    Extent.spanning.detects 3 1 2 := by
  norm_num [Extent.detects]

example {n : ℕ} (s : LineagePair n) (N : ℝ) (ω : Outcome n) (e : Extent) :
    hit e N 0 s ω = 1 := by cases e <;> simp [hit, Extent.detects]

example (ω : Outcome 1) : rate (hit .right 1 1) ω = 0 := by
  simp [rate]

private def pair01 : LineagePair 3 := ⟨{0, 1}, by decide⟩
private def pair02 : LineagePair 3 := ⟨{0, 2}, by decide⟩
private def leaf0 : KingmanBranch 3 := ⟨⟨3, by decide⟩, 0⟩

private theorem first_branch_both (h : RankedHistory 3) :
    leaf0 ∈ pairPath h pair01.val ∧ leaf0 ∈ pairPath h pair02.val := by
  simp [pairPath, pair01, pair02, branchBlock, leaf0, blocksAfter, List.finRange_succ]

-- A single short right clock on leaf zero prevents both hits, for any merger history.
example (ω : Outcome 3) (ht : 0 < (kingmanBranchLength 3 ω.1.1 leaf0 : ℝ))
    (hs : ENNReal.ofReal (ω.2 (true, leaf0) / (kingmanBranchLength 3 ω.1.1 leaf0 : ℝ)) < 1) :
    hit .right 1 1 pair01 ω = 0 ∧ hit .right 1 1 pair02 ω = 0 := by
  obtain ⟨ha, hb⟩ := first_branch_both ω.1.2
  constructor
  · exact hit_right_eq_zero_of_branch ha (by simpa only [one_mul] using ht)
      (by simpa only [one_mul, ENNReal.ofReal_one] using hs)
  · exact hit_right_eq_zero_of_branch hb (by simpa only [one_mul] using ht)
      (by simpa only [one_mul, ENNReal.ofReal_one] using hs)

-- Two blocks of two give two disjoint pairs, not a repeated pair on the pooled tree.
example : (blockPair (ℓ := 2) 0 (⟨{0, 1}, by decide⟩ : LineagePair 2)).val ∩
    (blockPair (ℓ := 2) 1 (⟨{0, 1}, by decide⟩ : LineagePair 2)).val = ∅ := by decide

-- At two leaves the whole path reads clocks with unit exposure. Right reach is exactly two;
-- left reach is one, so a threshold of three holds for the spanning event but not the right.
private def twoPair : LineagePair 2 := ⟨{0, 1}, by decide⟩
private def twoBranch : KingmanBranch 2 := ⟨⟨2, by decide⟩, 0⟩
private def marked (h : RankedHistory 2) : Outcome 2 :=
  ((fun _ => 1, h), fun u => if u.1 then 2 else 1)

private theorem marked_reach (h : RankedHistory 2) (side : Bool) :
    reach 1 twoPair side (marked h) = if side then 2 else 1 := by
  have hb : twoBranch ∈ pairPath h twoPair.val := by
    simp [pairPath, twoPair, twoBranch, branchBlock, blocksAfter, List.finRange_succ]
  apply le_antisymm
  · unfold reach
    apply iInf_le_of_le twoBranch
    cases side <;> norm_num [marked, kingmanBranchLength, hb]
  · apply le_iInf
    intro b
    by_cases hb' : b ∈ pairPath h twoPair.val <;> cases side <;>
      norm_num [marked, kingmanBranchLength, hb']

example (h : RankedHistory 2) :
    hit .spanning 1 3 twoPair (marked h) = 1 ∧ hit .right 1 3 twoPair (marked h) = 0 := by
  norm_num [hit, Extent.detects, marked_reach]

private noncomputable def fair := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩
private def coin (b : Bool) : ℝ := if b then 1 else 0

private theorem var_coin : variance coin fair = 1 / 4 := by
  let _ : IsProbabilityMeasure fair := by unfold fair; infer_instance
  rw [variance_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ .of_discrete (by simp [coin]) (by simp [coin]),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]
  norm_num

private theorem mean_coin : (∫ b, coin b ∂fair) = 1 / 2 := by
  rw [integral_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]

-- Three copies of a single fair coin: Ω = 3/4 but the count's actual variance is 9/4.
example : omega fair (fun _ : Fin 3 => coin) = 3 / 4 ∧
    variance (fun b => ∑ _ : Fin 3, coin b) fair = 9 / 4 := by
  constructor
  · norm_num [omega, var_coin]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [variance_const_mul, var_coin]; norm_num

-- Center all three summands, not just once; divide by the marginal, not the total, deviation.
example : standardized fair (fun _ : Fin 3 => coin) true = (3 / 2) / √(3 / 4) := by
  norm_num [standardized, centered, mean_coin, omega, var_coin, show coin true = 1 by rfl]

example : min (2 - (1 : ℝ)) (1 - 1) = 0 ∧ min (2 - (2 : ℝ)) (2 - 1) = 0 ∧
    min (2 - (3/2 : ℝ)) (3/2 - 1) = 1/2 := by norm_num

-- No assumed marginal: integrate under the actual four-leaf marked-tree probability law.
example (s : LineagePair 4) : (∫ u, hit .right 1 1 s u ∂law 4) = 1 / 3 := by
  rw [integral_hit_right s one_pos one_pos]; norm_num

-- The sign used in the weak-limit statement itself, not merely a deterministic cut fixture.
example : ¬ ConditionalSign (law 4) (hit .right 1 1) := not_conditionalSign_four

-- The same four-leaf block evaluated on a common eight-leaf outcome, not an independent copy.
example : ¬ ConditionalSign (law 8)
    (fun s : LineagePair 4 => hit .right 1 1 (blockPair (ℓ := 2) 1 s)) := by
  let e : Fin 4 ↪ Fin 8 :=
    (⟨fun a => ((1 : Fin 2), a), fun _ _ he => congrArg Prod.snd he⟩ : Fin 4 ↪ Fin 2 × Fin 4).trans
      finProdFinEquiv.toEmbedding
  exact not_conditionalSign_right e (by decide) one_pos one_pos (by norm_num)

end DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBD
