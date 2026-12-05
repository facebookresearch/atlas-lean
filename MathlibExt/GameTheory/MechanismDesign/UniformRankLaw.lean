/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VickreyRank
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
public import MathlibExt.Probability.Distributions.BetaOrderStatistic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The top two uniform rank densities for an auction -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw)
open MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

private lemma map_rank (m : ℕ) (i : Fin m) :
    (Measure.pi fun _ : Fin m => quantileLaw).map (fun t => orderStatistic t i) =
      betaMeasure ((i : ℕ) + 1) ((m : ℝ) - (i : ℕ)) := by
  have hind : iIndepFun (fun j (t : Fin m → ℝ) => t j) (Measure.pi fun _ => quantileLaw) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hμ (j : Fin m) : (Measure.pi fun _ : Fin m => quantileLaw).map (fun t => t j) =
      volume.restrict (Set.Icc 0 1) := by
    have h := (measurePreserving_eval (fun _ : Fin m => quantileLaw) j).map_eq
    change (Measure.pi fun _ : Fin m => quantileLaw).map (fun t => t j) = quantileLaw at h
    have he : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc 0 1 := by
      have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
      filter_upwards [hn] with x hx
      simp only [Set.mem_Icc, Set.mem_Ioc]
      exact and_congr_left' ⟨fun h => lt_of_le_of_ne h (Ne.symm hx), le_of_lt⟩
    rw [h, quantileLaw, Measure.restrict_congr_set he]
  exact (hasLaw_orderStatistic_betaMeasure (fun j => measurable_pi_apply j) hind hμ i).map_eq

/-- **The law of the highest of `n+2` uniform reports.** Let the `n+2` reports be independent,
each with law `quantileLaw`, the uniform law on the unit interval. The highest report,
`t (vickreyWinner t)`, has density `(n+2) x^(n+1)` relative to `quantileLaw`, so it has no mass
outside the unit interval. For two reports the density is `2x`. -/
theorem highestUnitLaw (n : ℕ) :
    (Measure.pi fun _ : Fin (n+2) => quantileLaw).map
      (fun t => t (vickreyWinner t)) =
      quantileLaw.withDensity (fun x => ENNReal.ofReal (((n : ℝ)+2) * x^(n+1))) := by
  have he : (fun t : Fin (n+2) → ℝ => t (vickreyWinner t)) =
      fun t => orderStatistic t ⟨n+1, by omega⟩ := by
    funext t
    exact apply_vickreyWinner_eq_orderStatistic t
  rw [he, map_rank]
  change betaMeasure (((n+1 : ℕ) : ℝ) + 1) (((n+2 : ℕ) : ℝ) - (n+1 : ℕ)) = _
  rw [show (((n+2 : ℕ) : ℝ) - (n+1 : ℕ)) = ((0 : ℕ) : ℝ)+1 by push_cast; ring,
    betaMeasure_nat_eq_withDensity (n+1) 0]
  simp [quantileLaw, Nat.cast_add, add_assoc]

/-- **The law of the second-highest of `n+2` uniform reports.** Let the `n+2` reports be
independent, each with law `quantileLaw`, the uniform law on the unit interval. The
second-highest report, `vickreyPrice t`, has density `(n+2)(n+1) (1-x) x^n` relative to
`quantileLaw`, so it has no mass outside the unit interval. For two reports the density is
`2(1-x)`. -/
theorem secondHighestUnitLaw (n : ℕ) :
    (Measure.pi fun _ : Fin (n+2) => quantileLaw).map (fun t => vickreyPrice t) =
      quantileLaw.withDensity
        (fun x => ENNReal.ofReal (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1 - x) * x ^ n)) := by
  have he : (fun t : Fin (n+2) → ℝ => vickreyPrice t) =
      fun t => orderStatistic t ⟨n, by omega⟩ := by
    funext t
    exact vickreyPrice_eq_orderStatistic (by omega) t
  rw [he, map_rank]
  change betaMeasure ((n : ℝ)+1) (((n+2 : ℕ) : ℝ)-(n : ℝ)) = _
  rw [show (((n+2 : ℕ) : ℝ)-(n : ℝ)) = ((1 : ℕ) : ℝ)+1 by push_cast; ring,
    betaMeasure_nat_eq_withDensity]
  congr 1
  funext x
  congr 1
  have hchoose : (n+1).choose n = n+1 := by
    have h := Nat.choose_symm (by omega : n ≤ n+1)
    have he : n+1-n = 1 := by omega
    rw [he, Nat.choose_one_right] at h
    exact h.symm
  simp only [hchoose, pow_one]
  push_cast
  ring

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
