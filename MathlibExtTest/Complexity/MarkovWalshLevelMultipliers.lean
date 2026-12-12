/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MarkovWalshLevelMultipliers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open MathlibExt.InformationTheory

example {n : ℕ} (a : Fin (n+1) → ℝ) (unit : a 0=1) (k : Fin (n+1))
    (bad : (∑ j,(a j*(Rat.castHom ℝ) ((binaryKrawtchouk n j).eval (k.val:ℚ)))) < 0) :
    ∃ (f : BoolCube n → ℝ) (x : BoolCube n), (∀ y,0≤f y) ∧
      (∑ S : Finset (Fin n),a ⟨S.card,by simpa using Nat.lt_succ_of_le S.card_le_univ⟩*
        boolFourierCoeff n f S*cubeChi n S x)<0 := by
  by_contra! no
  have h := (markov_walsh_level_multipliers a unit).2.1.2.mp (fun f pos x => no f x pos) k
  exact (div_neg_of_neg_of_pos bad (by positivity : 0<(2:ℝ)^n)).not_ge h
