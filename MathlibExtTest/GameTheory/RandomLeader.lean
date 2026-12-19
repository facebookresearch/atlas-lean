/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RandomLeader
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.RandomLeader

-- Eliminate one expert at each of two rounds. The remaining expert was right both times.
example : expectedMistakes (Finset.univ : Finset (Fin 3))
    [(fun e => decide (e ≠ 0), true), (fun e => decide (e ≠ 1), true)] = 5 / 6 := by
  have h₁ : (Finset.univ.filter fun e : Fin 3 => decide (e ≠ 0) = true).card = 2 := by decide
  have h₂ : ((Finset.univ.filter fun e : Fin 3 => decide (e ≠ 0) = true).filter
    fun e => decide (e ≠ 1) = true).card = 1 := by decide
  simp only [expectedMistakes, h₁, h₂, Finset.card_univ, Fintype.card_fin]; norm_num

-- With only one expert, following that expert cannot cost a mistake when the expert is perfect.
example (rs : List ((Fin 1 → Bool) × Bool)) (h : ∀ r ∈ rs, r.1 0 = r.2) :
    expectedMistakes Finset.univ rs ≤ 0 := by
  have hh : harmonic 1 = 1 := by norm_num [harmonic_succ]
  simpa only [hh, sub_self] using (harmonic_mistake_bound 1 (by decide)).1 rs ⟨0, h⟩
