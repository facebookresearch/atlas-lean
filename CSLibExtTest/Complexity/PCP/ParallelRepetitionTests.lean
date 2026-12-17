/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.ParallelRepetition
import Mathlib.Data.Fin.VecNotation

/-! # Tests for parallel repetition -/

namespace Cslib.ParallelRepetitionWanted

open Cslib.Complexity.PCP
open Cslib.Crypto.Framework (winProb_le_one)

-- One question pair, accepted exactly when both answers are `true`.
private noncomputable def bothTrue : TwoProverGame Unit Unit Bool Bool where
  questionLaw := PMF.pure ((), ())
  accept := fun _ _ a b => a && b

private theorem bothTrue_value : bothTrue.value = 1 := by
  obtain ⟨⟨σ, hσ⟩, hmax⟩ := bothTrue.isGreatest_successProb
  apply le_antisymm
  · rw [← hσ]
    exact winProb_le_one _
  · have h : bothTrue.successProb (fun _ => true, fun _ => true) = 1 := by
      rw [bothTrue.successProb_of_questionLaw_eq_pure _ ((), ()) rfl]
      rfl
    rw [← h]
    exact hmax (Set.mem_range_self _)

-- The two-fold repetition accepts exactly when both coordinates do.
example (xs ys : Fin 2 → Unit) (as bs : Fin 2 → Bool) :
    (parallelRepetition bothTrue 2).1.accept xs ys as bs = true ↔
      (as 0 && bs 0) = true ∧ (as 1 && bs 1) = true := by
  rw [(parallelRepetition bothTrue 2).2.2.1, Fin.forall_fin_two]
  rfl

-- The two-fold repetition rejects when one coordinate is rejected.
example : (parallelRepetition bothTrue 2).1.accept (fun _ => ()) (fun _ => ())
    ![true, false] ![true, true] = false := by
  rw [← Bool.not_eq_true, (parallelRepetition bothTrue 2).2.2.1, Fin.forall_fin_two]
  decide

-- The one-fold repetition reads the original law at coordinate zero.
example {X Y A B : Type} [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (q : (Fin 1 → X) × (Fin 1 → Y)) :
    (parallelRepetition G 1).1.questionLaw q = G.questionLaw (q.1 0, q.2 0) := by
  rw [(parallelRepetition G 1).2.1, Fin.prod_univ_one]

-- The zero-fold repetition accepts every answer.
example {X Y A B : Type} [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (xs : Fin 0 → X) (ys : Fin 0 → Y) (as : Fin 0 → A)
    (bs : Fin 0 → B) : (parallelRepetition G 0).1.accept xs ys as bs = true :=
  ((parallelRepetition G 0).2.2.1 xs ys as bs).2 fun j => j.elim0

-- A game of value one keeps value one: the lower bound `1 ^ 3` is attained.
example : (parallelRepetition bothTrue 3).1.value = 1 := by
  apply le_antisymm
  · obtain ⟨⟨σ, hσ⟩, -⟩ := (parallelRepetition bothTrue 3).1.isGreatest_successProb
    rw [← hσ]
    exact winProb_le_one _
  · simpa [bothTrue_value] using (parallelRepetition bothTrue 3).2.2.2

end Cslib.ParallelRepetitionWanted
