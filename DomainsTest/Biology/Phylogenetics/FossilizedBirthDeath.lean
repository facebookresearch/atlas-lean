/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.FossilizedBirthDeath
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary and mixed-tree checks for the fossilized birth–death model -/

@[expose] public section

noncomputable section

namespace DomainsTest.Biology.FossilizedBirthDeath

open Domains.Biology.FossilizedBirthDeath

private def rates (f : ℝ) (hf : 0 ≤ f) : GrowingRates :=
  ⟨⟨3, 1, f, ⟨1, by norm_num, le_rfl⟩, by norm_num, by norm_num, hf⟩, by norm_num, by norm_num⟩

-- No fossils is a boundary of the bijection, not a singular case.
example : (diversificationEquiv (rates 0 le_rfl)).sampling.val = 0 ∧
    c₁ (rates 0 le_rfl) = 2 := by
  constructor
  · change (0 : ℝ) / (1 + 0) = 0; norm_num
  · norm_num [c₁, rates, Real.sqrt_eq_iff_mul_self_eq]

-- Check explicit inverse coordinates independently of the equivalence's formal inverse laws.
example : let v : Diversification :=
    ⟨⟨2, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩,
      ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩⟩
    let p := (diversificationEquiv.symm v).val
    p.birth = 3 ∧ p.death = 1 ∧ p.fossil = 3 ∧ p.present.val = 1 / 2 := by
  dsimp only
  change (2 : ℝ) / (1 - 1 / 3) = 3 ∧ _ ∧ _ ∧ _
  norm_num [diversificationEquiv, Diversification.toRates]

-- With all three event rates zero and complete sampling, only the extant tip remains.
example (h : ℝ) :
    let p : Rates := ⟨0, 0, 0, ⟨1, by norm_num, le_rfl⟩, le_rfl, le_rfl, le_rfl⟩
    ∀ F : Option SampledTree → ENNReal, finiteMass p 1 h F = F (some .extant) := by
  intro p F
  simp [finiteMass, p]

-- At depth one extinction can terminate the lineage without a recursive call.
example : let p : Rates := ⟨0, 1, 0, ⟨1, by norm_num, le_rfl⟩, le_rfl, by norm_num, le_rfl⟩
    finiteMass p 1 1 (fun g => if g.isNone then 1 else 0) = ENNReal.ofReal (1 - Real.exp (-1)) := by
  intro p
  simpa [finiteMass, p] using firstEventIntegral (a := 1) (h := 1) (by norm_num) (by norm_num)

-- A terminal fossil alone cannot satisfy the conditioning on extant sampling.
example (p : GrowingRates) : treeDensity p (.tip 1) 3 = 0 := by
  simp [treeDensity, SampledTree.events]

-- Distinct branches may both end at the present, but two positive-age events cannot tie.
example : ¬ (SampledTree.split 3 (.ancestor 1 .extant) (.tip 1)).Dated 4 := by
  norm_num [SampledTree.Dated, SampledTree.eventAges, List.disjoint_left]

-- The age of the unary fossil cancels; the split and terminal-fossil ages do not.
example (p : GrowingRates) {z : ℝ} (hz : 2 < z) (hz' : z < 4) :
    treeDensity p (.ancestor z (.split 2 (.tip 1) .extant)) 4 =
      p.1.fossil * p.1.present.val * q p 4 / (2 * extantSurvival p 4) *
        (2 * p.1.birth * q p 2) * (p.1.fossil * p₀ p 1 / q p 1) := by
  rw [treeDensity_eq_product]
  · norm_num [SampledTree.events, Nat.factorial]
  · change (0 < z ∧ z < 4) ∧ (0 < (2 : ℝ) ∧ 2 < z) ∧ (0 < (1 : ℝ) ∧ 1 < 2) ∧
      0 < (2 : ℝ) ∧ ([1] : List ℝ).Disjoint []
    exact ⟨⟨lt_trans (by norm_num) hz, hz'⟩, ⟨by norm_num, hz⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, by simp⟩
  · norm_num [SampledTree.events]

end DomainsTest.Biology.FossilizedBirthDeath
