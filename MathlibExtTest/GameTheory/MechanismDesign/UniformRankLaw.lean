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

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
