/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.ScoringCycleCancellation

open MathlibExt.GameTheory.SocialChoice ArrowWanted

-- With no other voters a complete cycle ties every pair, even with nonconstant weights.
example {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} [NeZero m]
    (r : A ≃ Fin m) (Q : Profile A (Fin 0 ⊕ Fin m)) (w : ℕ → ℝ) (hw : AntitoneOn w (Set.Iio m))
    (h : ∀ (j : Fin m) (a b : A), (Q (.inr j)).lt a b ↔ r a + j < r b + j) (a b : A) :
    (∑ i, w (rankAbove (Q i) a)) = ∑ i, w (rankAbove (Q i) b) := by
  exact (positionalScoring_cancel_cycle r w hw (fun i : Fin 0 ↦ Fin.elim0 i) Q
    (fun i ↦ Fin.elim0 i) h a b).2.mpr (by simp)
