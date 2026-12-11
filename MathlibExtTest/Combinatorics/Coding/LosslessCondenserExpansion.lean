/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion
import Mathlib.Tactic.NormNum

/-!
# Four labeled edges

Compare endpoints $0,0,1,2$ with four distinct endpoints. Separately, two output vertices
cannot carry a law capped at one quarter, regardless of the tolerated statistical distance.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace LosslessCondenserExpansionTest

open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion Finset

/-- **Parallel-edge penalty.** Four equally likely edges hit three of four possible vertices,
with exactly one repeated endpoint. The least distance to a quarter-capped law is one quarter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.3, Proof of Proposition 6.33, p. 193; The edge repair motivates this test; four labels with three distinct endpoints give optimal TV cost 1/4 here. -/
theorem parallel : let f := fun i : Fin 4 ↦ if i = 3 then 0 else i
    IsLeast {d : ℝ | ∃ q, Capped (1/4) q ∧ tv (empirical f) q = d} (1/4) := by
  intro f
  obtain ⟨hl,T,_,_,hq,ht⟩ := repair_flat f le_rfl
  have hn : (univ.image f).card = 3 := by dsimp [f]; decide +kernel
  norm_num [hn] at hl hq ht
  exact ⟨⟨_, hq, ht⟩, fun _ ⟨q,hq',he⟩ ↦ he ▸ hl q hq'⟩

example : ∃ q, Capped (1/4) q ∧ tv (empirical (id : Fin 4 → Fin 4)) q = 0 := by
  obtain ⟨T,_,_,hq,ht⟩ := (repair_flat (id : Fin 4 → Fin 4) le_rfl).2
  exact ⟨_, by simpa using hq, by simpa using ht⟩

example : ¬ ∃ q : Fin 2 → ℝ, Capped (1/4) q := by
  rintro ⟨q,hq⟩; have := feasible (N := 4) (by decide) hq; simp at this

end LosslessCondenserExpansionTest
