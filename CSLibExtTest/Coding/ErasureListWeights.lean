/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ErasureListWeights
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Module

section
variable {F ι : Type*} [Field F] [Fintype ι]
private theorem generalizedHammingWeight_eq_top_of_finrank_lt (C : LinearCode F ι) {r : ℕ}
    (hr : finrank F C < r) : generalizedHammingWeight C r = ⊤ := by
  apply top_unique
  refine le_iInf fun D ↦ le_iInf fun hd ↦ ?_
  exact (hr.not_ge (hd ▸ D.finrank_le)).elim

end

-- A unit list bound recovers the usual strict minimum-distance test.
example {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] (C : LinearCode F ι)
    (e : ℕ) : IsErasureListDecodable C e 1 ↔ (e : ℕ∞) < C.minDist := by
  simpa only [Nat.log_one_right, Nat.zero_add, generalizedHammingWeight_one] using
    isErasureListDecodable_iff_lt_generalizedHammingWeight C e 1 le_rfl

-- With all two binary positions erased there are four completions: three slots fail, four suffice.
example : let C : LinearCode (ZMod 2) (Fin 2) := ⊤
    ¬ IsErasureListDecodable C 2 3 ∧ IsErasureListDecodable C 2 4 := by
  intro C
  have hdim : finrank (ZMod 2) C = 2 := by
    simp only [C, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h₂ : generalizedHammingWeight C 2 ≤ 2 := by
    let D : Submodule (ZMod 2) C := ⊤
    have hD : finrank (ZMod 2) D = 2 := (finrank_top _ _).trans hdim
    have hcard := (subcodeSupport D).card_le_univ
    refine iInf_le_of_le D <| iInf_le_of_le hD ?_
    exact_mod_cast (show (subcodeSupport D).card ≤ 2 by simpa using hcard)
  rw [isErasureListDecodable_iff_lt_generalizedHammingWeight C 2 3 (by decide),
    isErasureListDecodable_iff_lt_generalizedHammingWeight C 2 4 (by decide), ZMod.card,
    show Nat.log 2 3 + 1 = 2 by decide, show Nat.log 2 4 + 1 = 3 by decide,
    generalizedHammingWeight_eq_top_of_finrank_lt C (r := 3) (by omega)]
  exact ⟨h₂.not_gt, ENat.natCast_lt_top 2⟩

-- The zero code has no one-dimensional subcode, even at positive block length.
example : generalizedHammingWeight (⊥ : LinearCode (ZMod 2) (Fin 5)) 1 = ⊤ := by
  apply generalizedHammingWeight_eq_top_of_finrank_lt
  rw [finrank_bot]
  decide
