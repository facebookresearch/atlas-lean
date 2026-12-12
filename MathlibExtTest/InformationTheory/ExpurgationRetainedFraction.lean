/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExpurgationRetainedFraction

open InformationTheory

-- For three messages the fraction two thirds retains at least two messages.
example {X Y : Type*} (W : X → PMF Y) (E : Fin 3 → X) (g : Y → Fin 3) (ε : ℝ) (hε : 0 ≤ ε)
    (h : (∑ m, ((W (E m)).toOuterMeasure {y | g y ≠ m}).toReal) / 3 ≤ (1-2/3)*ε) :
    ∃ S : Finset (Fin 3), 2 ≤ S.card ∧
      ∃ g' : Y → S, ∀ m : S, ((W (E m.val)).toOuterMeasure {y | g' y ≠ m}).toReal ≤ ε := by
  obtain ⟨S,hs,hg⟩ := (channel_expurgation (by decide : 0 < 3) W E g
    (show (2/3:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num) hε).1 (by simpa using h)
  norm_num at hs
  exact ⟨S, by exact_mod_cast hs, hg⟩
