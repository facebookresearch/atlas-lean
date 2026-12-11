/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.KTupleParsimonyInconsistency

/-! # Quartet score comparisons for blocks of sites -/

@[expose] public section

open Cslib.Bioinformatics.Phylogenetics.FelsensteinZone
open Domains.Biology.Phylogenetics.KTupleParsimony

-- No site means no preference, even for weights that assign all their mass to one split.
example (w : (Fin 4 → Bool) → ℝ) : blockScore w 0 0 1 2 3 = blockScore w 0 0 2 1 3 := by
  apply sub_eq_zero.mp
  rw [blockScore_sub, pow_zero, pow_zero, sub_self]

-- The strict inequality persists for pairs and triples, and in fact for every positive k.
example (k : ℕ) :
    blockScore (patternProb (2/5) (1/10) (2/5) (1/10) (1/10)) (k+1) 0 2 1 3 <
      blockScore (patternProb (2/5) (1/10) (2/5) (1/10) (1/10)) (k+1) 0 1 2 3 := by
  apply blockScore_wrong_lt <;> norm_num [Set.mem_Icc]

-- The five-leaf example distinguishes the one-site score from the score of a pair.
example : 1 < fiveTaxonBlockScore 1 0 1 2 3 4 ∧ 3 / 2 < fiveTaxonBlockScore 2 0 1 2 3 4 := by
  obtain ⟨h₁, h₂, _, _⟩ := fiveTaxonPairScore_witness
  rw [h₁, h₂]
  norm_num

-- Transfer the four exact rational witnesses to the real scores used in the model theorem.
example : fiveExpected 2 1 (91/256) (1/10) 0 1 2 3 4 = 5124899 / 5120000 ∧
    fiveExpected 2 2 (91/256) (1/10) 0 1 2 3 4 = 46085816200981 / 26214400000000 ∧
    fiveExpected 2 2 (91/256) (1/10) 4 2 1 3 0 = 11446769392093 / 6553600000000 ∧
    fiveExpected 2 2 (91/256) (1/10) 0 3 4 1 2 = 11446769392093 / 6553600000000 := by
  obtain ⟨h₁, h₂, h₃, h₆⟩ := fiveTaxonPairScore_witness
  simp only [fiveExpected_eq_fiveTaxonBlockScore, h₁, h₂, h₃, h₆]
  norm_num

-- All four alphabet-size/block-length combinations from Theorems 2 and 3 are interior cases.
example (r k : ℕ) (hr : r = 2 ∨ r = 4) (hk : k = 2 ∨ k = 3) :
    ∃ p q : ℝ, 0 < q ∧ q < p ∧ p < 1 / (r : ℝ) ∧
      fiveExpected r k p q 0 3 4 1 2 < fiveExpected r k p q 0 1 2 3 4 :=
  fiveTaxon_inconsistent (by omega) (by omega)
