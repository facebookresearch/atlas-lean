/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR

/-! # Tests for pedigree observation and false discovery estimation -/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def twoThirds : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩

-- Put the single true call last, not first. The two spurious calls are never observed, so
-- the probability of observing exactly one of the three candidates is 1/4.
example :
    let μ := bernoulliMeasure true false quarter
    let seen := fun i : Fin 3 => if i = 2 then ({true} : Set Bool) else ∅
    μ.real {ω | {i | ω ∈ seen i}.ncard = 1} = 1 / 4 := by
  dsimp only
  let μ := bernoulliMeasure true false quarter
  let e : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩
  let seen (i : Fin 3) : Set Bool := if i = 2 then {true} else ∅
  have h := hasLaw_observedCount (μ := μ) e seen (q := quarter)
    (fun _ => by simp [seen, e]) ((iIndepSet_iff_iIndep _ _).2 iIndep.of_subsingleton)
    (fun _ => by
      change μ.real (if (2 : Fin 3) = 2 then {true} else ∅) = quarter
      simp [μ]) (by
      intro i hi
      have hne : i ≠ 2 := fun h => hi ⟨0, h.symm⟩
      simp [seen, hne])
  have hm := h.measureReal_eq (p := (· = 1)) (measurableSet_singleton 1)
  change μ.real {ω | {i | ω ∈ seen i}.ncard = 1} = _
  calc
    _ = (binomial 1 quarter).real {1} := hm
    _ = _ := by simp [quarter]

-- For y > 0, q = 1/4 and no observed calls, the least fitted false fraction is one.
example {y : ℕ} (hy : 0 < y) :
    IsLeast (falseDiscoveryFraction y '' {n ∈ Set.Icc 0 y |
      IsMaxOn (fun m => (binomial m quarter).real {0}) (Set.Icc 0 y) n}) 1 := by
  simpa using isLeast_fitted_falseDiscoveryFraction (q := quarter) (z := 0)
    (by norm_num [quarter]) (by norm_num [quarter]) hy (Nat.zero_le _)

-- With five candidates, fitted counts 5 and 4 give false fractions 0 and 1/5, respectively.
example : falseDiscoveryFraction 5 5 = 0 ∧ falseDiscoveryFraction 5 4 = 1 / 5 := by
  norm_num [falseDiscoveryFraction]

-- With y = 6, z = 3 and q = 2/3, the least fitted false fraction is 1/3.
example : IsLeast (falseDiscoveryFraction 6 '' {n ∈ Set.Icc 3 6 |
    IsMaxOn (fun m => (binomial m twoThirds).real {3}) (Set.Icc 3 6) n}) (1 / 3) := by
  have h := isLeast_fitted_falseDiscoveryFraction (q := twoThirds) (z := 3) (y := 6)
    (by norm_num [twoThirds]) (by norm_num [twoThirds]) (by decide) (by decide)
  convert h using 1
  have hf : ⌊3 / (twoThirds : ℝ)⌋₊ = 4 :=
    (Nat.floor_eq_iff (by norm_num [twoThirds])).2 (by norm_num [twoThirds])
  norm_num [hf]

-- Neither marginal is one half, and first-only and second-only are distinguishable.
example : siblingPatternProb quarter twoThirds (false, false) = 1 / 4 ∧
    siblingPatternProb quarter twoThirds (true, false) = 1 / 12 ∧
    siblingPatternProb quarter twoThirds (false, true) = 1 / 2 ∧
    siblingPatternProb quarter twoThirds (true, true) = 1 / 6 := by
  norm_num [siblingPatternProb, quarter, twoThirds]

-- If the second child is never observed, normalization includes the two zero cells; the
-- remaining first-only and neither probabilities exhaust the mass, for every first marginal.
example (q : unitInterval) :
    siblingPatternProb q 0 (true, false) + siblingPatternProb q 0 (false, false) = 1 := by
  have h := sum_siblingPatternProb q 0
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  have hz (b : Bool) : siblingPatternProb q 0 (b, true) = 0 := by simp [siblingPatternProb]
  simpa only [hz, zero_add] using h

-- If a call is never observed in the first child and always in the second, all mass is second-only.
example (b : Bool × Bool) : siblingPatternProb 0 1 b = if b = (false, true) then 1 else 0 := by
  obtain ⟨b, c⟩ := b
  cases b <;> cases c <;> norm_num [siblingPatternProb]

-- Apply the count law to an actual one-call, two-child experiment, including endpoint
-- marginals: the only true call goes in first-only, never in neither or both.
example :
    let X := fun (_ : Fin 1) (_ : Unit) => true
    let Y := fun (_ : Fin 1) (_ : Unit) => false
    HasLaw (fun ω b => #{i | (X i ω, Y i ω) = b})
      (multinomial 1 (siblingPatternProb 1 0)
        (siblingPatternProb_nonneg 1 0) (sum_siblingPatternProb 1 0)).toMeasure
          (Measure.dirac ()) := by
  dsimp only
  apply hasLaw_siblingCounts
  · exact fun _ => measurable_const
  · exact fun _ => measurable_const
  · exact fun _ => indepFun_const_left true (fun _ : Unit => false)
  · exact iIndepFun.of_subsingleton
  · intro i
    simp
  · intro i
    simp

-- Perfectly coupled observations with nontrivial marginals do not obey the product table.
example :
    let μ := bernoulliMeasure true false quarter
    μ.real {b : Bool | (b, b) = (true, false)} ≠
      siblingPatternProb quarter quarter (true, false) := by
  have he : {b : Bool | (b, b) = (true, false)} = ∅ := by
    ext b
    cases b <;> simp
  norm_num [he, siblingPatternProb, quarter]
