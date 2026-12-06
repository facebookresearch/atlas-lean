/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RankIntegral
import MathlibExt.GameTheory.MechanismDesign.UniformRankLaw
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MeasureTheory Set Filter
open scoped ENNReal Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw)

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

-- A monotone recoding can create a top tie; the recoded runner-up is still the price.
example (b : Fin 3 → ℝ) : vickreyPrice (fun i => min (b i) 2) = min (vickreyPrice b) 2 := by
  have h : MonotoneOn (fun x : ℝ => min x 2) Set.univ :=
    fun _ _ _ _ hab => min_le_min hab le_rfl
  exact vickreyPrice_monotone_transform (m := 3) (b := b) (f := fun x => min x 2)
    (by decide) h (fun _ => Set.mem_univ _)

-- At a tied positive atom the actual second price is the tied value, not zero.
example : (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ))) = 3 := by
  have hdir : ∀ᵐ t ∂(Measure.dirac (3 : ℝ)), t ∈ ({3} : Set ℝ) := by
    rw [ae_iff]
    simp
  have htwo : ∀ᵐ t ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ)),
      ∀ j, t j ∈ ({3} : Set ℝ) := by
    rw [ae_all_iff]
    intro j
    exact Measure.tendsto_eval_ae_ae.eventually hdir
  have he : (fun t : Fin 2 → ℝ => vickreyPrice t) =ᵐ[Measure.pi fun _ : Fin 2 => Measure.dirac (3 : ℝ)]
      (fun _ => 3) := by
    filter_upwards [htwo] with t ht
    have e (j : Fin 2) : t j = 3 := ht j
    rw [vickreyPrice_eq_orderStatistic (by decide : 2 ≤ 2)]
    exact e _
  rw [integral_congr_ae he]
  simp

-- No false n=0 side condition: the one-bidder Vickrey price is zero at all reports.
example (b : Fin 1 → ℝ) : vickreyPrice b = 0 := by
  simp [vickreyPrice, Finset.univ_unique, Fin.eq_zero (vickreyWinner b)]

-- Two quantiles: the runner-up and winner have different order densities.
example : (Measure.pi fun _ : Fin 2 => quantileLaw).map (fun t => vickreyPrice t) =
    quantileLaw.withDensity (fun x => ENNReal.ofReal (2 * (1-x))) := by
  simpa using secondHighestUnitLaw 0

example : (Measure.pi fun _ : Fin 2 => quantileLaw).map (fun t => t (vickreyWinner t)) =
    quantileLaw.withDensity (fun x => ENNReal.ofReal (2 * x)) := by
  simpa using highestUnitLaw 0

-- The top-tail contribution survives even though the slope of this curve is zero.
example : 2 * 1 * (∫ q in (0 : ℝ)..1, (1 : ℝ) * (1-q)^0) = 2 := by
  simpa only [Nat.cast_zero, zero_add, mul_one] using equalRevenue_rank_eq 0 1

-- The linear and constant evaluations hold for every real slope or level, negative ones included.
example : 2 * 1 * (∫ q in (0 : ℝ)..1, (-1 * q) * (1 - q) ^ 0) = -1 := by
  simpa only [Nat.cast_zero, zero_add] using constant_value_rank_eq 0 (-1)

example : 3 * 2 * (∫ q in (0 : ℝ)..1, (-2 : ℝ) * (1 - q) ^ 1) = 3 * (-2) := by
  have h := equalRevenue_rank_eq 1 (-2)
  norm_num at h ⊢
  linarith

-- Both laws put no mass outside the unit interval: none above `1`, none at or below `0`.
example (n : ℕ) :
    (Measure.pi fun _ : Fin (n+2) => quantileLaw).map (fun t => t (vickreyWinner t)) (Ioi 1) =
      0 ∧
    (Measure.pi fun _ : Fin (n+2) => quantileLaw).map (fun t => vickreyPrice t) (Iic 0) = 0 := by
  have h1 : quantileLaw (Ioi 1) = 0 := by
    rw [quantileLaw, Measure.restrict_apply measurableSet_Ioi]
    exact measure_mono_null (fun x hx => absurd hx.2.2 (not_le.2 hx.1)) measure_empty
  have h0 : quantileLaw (Iic 0) = 0 := by
    rw [quantileLaw, Measure.restrict_apply measurableSet_Iic]
    exact measure_mono_null (fun x hx => absurd hx.1 (not_le.2 hx.2.1)) measure_empty
  rw [highestUnitLaw, secondHighestUnitLaw]
  exact ⟨withDensity_absolutelyContinuous _ _ h1, withDensity_absolutelyContinuous _ _ h0⟩

/-- Evaluate a concrete Vickrey price: a known winner `w` and a largest other bid `b j`. -/
lemma vickreyPrice_eq_of_winner {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {b : Fin m → ℝ}
    {w j : Fin m} (hw : vickreyWinner b = w) (hjw : j ≠ w) (hj : ∀ k, k ≠ w → b k ≤ b j) :
    vickreyPrice b = b j :=
  le_antisymm ((vickreyPrice_le_iff hm b _).2 fun k hk => hj k (hw ▸ hk))
    ((vickreyPrice_le_iff hm b _).1 le_rfl j (hw ▸ hjw))

lemma vickreyPrice_135 : vickreyPrice (![1, 3, 5] : Fin 3 → ℝ) = 3 :=
  vickreyPrice_eq_of_winner (b := ![1, 3, 5]) (w := 2) (j := 1) (by decide)
    (vickreyWinner_eq_of_forall_lt fun j => by fin_cases j <;> norm_num) (by decide)
    (fun k => by fin_cases k <;> norm_num)

-- A concrete tie: capping the bids `(1, 3, 5)` in `[0, 10]` at `2` gives `(1, 2, 2)`, two top bids
-- tied at `2`, and the price `2 = min 3 2`.
example : (fun i => min ((![1, 3, 5] : Fin 3 → ℝ) i) 2) = ![1, 2, 2] ∧
    vickreyPrice (fun i => min ((![1, 3, 5] : Fin 3 → ℝ) i) 2) = 2 := by
  have h : MonotoneOn (fun x : ℝ => min x 2) (Icc 0 10) :=
    fun _ _ _ _ hab => min_le_min hab le_rfl
  refine ⟨by funext i; fin_cases i <;> norm_num, ?_⟩
  rw [vickreyPrice_monotone_transform (by decide) h (fun i => by fin_cases i <;> norm_num),
    vickreyPrice_135]
  norm_num

-- Misapplied: `|x|` is monotone on `[0, ∞)`, but the bid `-3` lies outside it. Then the recoded
-- price `2` differs from `|1| = 1`.
example : vickreyPrice (![-3, 1, 2] : Fin 3 → ℝ) = 1 ∧
    vickreyPrice (fun i => |(![-3, 1, 2] : Fin 3 → ℝ) i|) = 2 := by
  constructor
  · exact vickreyPrice_eq_of_winner (b := ![-3, 1, 2]) (w := 2) (j := 1) (by decide)
      (vickreyWinner_eq_of_forall_lt fun j => by fin_cases j <;> norm_num) (by decide)
      (fun k => by fin_cases k <;> norm_num)
  · rw [vickreyPrice_eq_of_winner (b := fun i => |(![-3, 1, 2] : Fin 3 → ℝ) i|) (w := 0) (j := 2)
      (by decide) (vickreyWinner_eq_of_forall_lt fun j => by fin_cases j <;> norm_num)
      (by decide) (fun k => by fin_cases k <;> norm_num)]
    norm_num

-- Misapplied: with one bid the price is `0`, so recoding by `x ↦ x + 1` gives `0`, not `1`.
example : vickreyPrice (fun i => (fun _ : Fin 1 => (0 : ℝ)) i + 1) ≠
    vickreyPrice (fun _ : Fin 1 => (0 : ℝ)) + 1 := by
  have h0 (b : Fin 1 → ℝ) : vickreyPrice b = 0 := by
    simp [vickreyPrice, Finset.univ_unique, Fin.eq_zero (vickreyWinner b)]
  rw [h0, h0]
  norm_num


/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.highestUnitLaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms highestUnitLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.secondHighestUnitLaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secondHighestUnitLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.vickreyPrice_monotone_transform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vickreyPrice_monotone_transform

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integral_secondRankRevenue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_secondRankRevenue_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.constant_value_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_value_rank_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.equalRevenue_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equalRevenue_rank_eq

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
