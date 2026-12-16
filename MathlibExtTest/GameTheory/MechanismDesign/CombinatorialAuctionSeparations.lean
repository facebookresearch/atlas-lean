/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparationsNoWalrasian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-! Uniform unit demand. -/

-- Computed from the definition: the pair is worth no more than a singleton.
example : unitDemandPair {0, 1} = unitDemandPair {0} := by norm_num [unitDemandPair]

-- At prices one half each, a singleton strictly beats the pair, from the definition.
example : unitDemandPair {0, 1} - ∑ j ∈ ({0, 1} : Finset (Fin 2)), ![1 / 2, 1 / 2] j <
    unitDemandPair {0} - ∑ j ∈ ({0} : Finset (Fin 2)), ![(1 : ℝ) / 2, 1 / 2] j := by
  rw [sum_pair (by decide)]
  norm_num [unitDemandPair]

-- A client applies gross substitutes to a tie at price zero: after only good `1` rises,
-- some demanded bundle keeps good `0`.
example : ∃ T ∈ demand unitDemandPair ![0, 1], (0 : Fin 2) ∈ T := by
  obtain ⟨T, hT, hkeep⟩ := unitDemandPair_isGrossSubstitutes 0 ![0, 1] (fun _ => le_rfl)
    (fun j => by fin_cases j <;> norm_num) {0, 1}
    ((mem_demand_unitDemandPair_zero _).mpr (insert_nonempty _ _))
  exact ⟨T, hT, hkeep 0 (by decide) (by norm_num)⟩

-- The tie-breaking characterization excludes the pair once good `1` costs anything.
example : ({0, 1} : Finset (Fin 2)) ∉ demand unitDemandPair ![0, 1 / 4] := by
  rw [mem_demand_unitDemandPair_raise (by norm_num)]
  decide

/-! `min 4 (2a + 2b + 4c)`. -/

-- Values at the probe bundles, from the definition.
example : submodularNotGS {0, 1} = 4 ∧ submodularNotGS {2} = 4 ∧
    submodularNotGS univ = 4 ∧ submodularNotGS {0} = 2 := by
  have h : submodularNotGSNat {0, 1} = 4 ∧ submodularNotGSNat {2} = 4 ∧
      submodularNotGSNat univ = 4 ∧ submodularNotGSNat {0} = 2 := by decide
  simp only [submodularNotGS, h.1, h.2.1, h.2.2.1, h.2.2.2]
  norm_num

-- The old demand computed by hand: `{0, 1}` has surplus three, `{2}` only two.
example : submodularNotGS {2} - (submodularNotGSOldPrice 2 : ℝ) <
    submodularNotGS {0, 1} - ((submodularNotGSOldPrice 0 : ℝ) + submodularNotGSOldPrice 1) := by
  have h2 : submodularNotGSNat {2} = 4 := by decide
  have h01 : submodularNotGSNat {0, 1} = 4 := by decide
  simp only [submodularNotGS, h2, h01, submodularNotGSOldPrice]
  norm_num

example : ({0, 1} : Finset (Fin 3)) ∉
    demand submodularNotGS (fun j => (submodularNotGSNewPrice j : ℝ)) := by
  rw [mem_demand_submodularNotGS_new]
  decide

/-! Cardinality `0, 2, 2, 3`. -/

example : xosNotSubmodular univ = 3 := by
  norm_num [xosNotSubmodular, xosNotSubmodularNat]

-- The all-ones clause supports the grand bundle and is bounded on a pair.
example : xosNotSubmodularSupport univ = 3 ∧ xosNotSubmodularSupport {1, 2} = 1 := by decide

-- A client extracts a supporting clause of a pair and evaluates it on a singleton.
example : ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 = 2 ∧ w 2 ≤ 2 := by
  obtain ⟨w, hw0, hle, heq⟩ := xosNotSubmodular_xos {0, 1}
  have hs := hle {2}
  have c2 : ({2} : Finset (Fin 3)).card = 1 := by decide
  have c01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [sum_pair (by decide)] at heq
  simp only [xosNotSubmodular, c2, c01, xosNotSubmodularNat, sum_singleton] at hs heq
  exact ⟨w, hw0, by exact_mod_cast heq, by exact_mod_cast hs⟩

/-! Cardinality `0, 2, 3, 5`. -/

-- The grand bundle costs less than the sum of a singleton and a pair, as subadditivity needs.
example : subadditiveNotXOS univ ≤ subadditiveNotXOS {0} + subadditiveNotXOS {1, 2} := by
  have := subadditiveNotXOS_subadditive {0} {1, 2}
  rwa [show ({0} ∪ {1, 2} : Finset (Fin 3)) = univ by decide] at this

-- The uniform clause of weight five thirds is exact on the grand bundle but exceeds a pair.
example : ¬ ((5 : ℝ) / 3 + 5 / 3 ≤ subadditiveNotXOS {0, 1}) := by
  have c : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  simp only [subadditiveNotXOS, c, subadditiveNotXOSNat]
  norm_num

-- A clause bounded by the valuation cannot sum to five on the grand bundle.
example (w : Fin 3 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hdom : ∀ T : Finset (Fin 3), ∑ j ∈ T, w j ≤ subadditiveNotXOS T) : ∑ j, w j ≠ 5 := by
  intro h
  apply subadditiveNotXOS_no_support_univ
  refine ⟨w, hw, hdom, ?_⟩
  simpa [subadditiveNotXOS, subadditiveNotXOSNat] using h

/-! Example 11.14. -/

-- The intuitive candidate fails: at prices `(2, 2)` the pair-only bidder rejects the pair.
example : ¬ IsWalrasian noWalrasianValue ![∅, univ] ![2, 2] := by
  intro h
  have := h.demand 1 ∅
  have hne : (∅ : Finset (Fin 2)) ≠ univ := by decide
  simp [noWalrasianValue, noWalrasianValueNat, hne, Fin.sum_univ_two] at this
  norm_num at this

-- The fractional point gives the unit-demand bidder one half of a singleton.
example : noWalrasianFractional 0 {1} = 1 / 2 ∧ noWalrasianFractional 0 univ = 0 := by
  constructor <;> norm_num [noWalrasianFractional, noWalrasianHalfNat]

-- A client combines the gap with the integral optimum.
example : ∃ A : Fin 2 → Finset (Fin 2), Set.univ.PairwiseDisjoint A ∧
    ∑ i, noWalrasianValue i (A i) = 3 ∧
      ∑ i, noWalrasianValue i (A i) <
        (configurationLP noWalrasianValue).primalObjective noWalrasianFractional :=
  ⟨_, noWalrasianValue_integral_opt.1, noWalrasianValue_integral_opt.2,
    noWalrasianValue_integral_lt_fractional _ noWalrasianValue_integral_opt.1⟩

example (p : Fin 2 → ℝ) : ¬ IsWalrasian noWalrasianValue ![{0}, {1}] p :=
  noWalrasianValue_not_isWalrasian _ p

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
