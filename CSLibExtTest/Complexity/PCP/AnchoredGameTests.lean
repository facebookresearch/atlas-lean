/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.AnchoredGame

/-! # Tests for anchoring a two-prover game

With `α = 1` both questions are always replaced, so the anchored question law is the point mass
at `(none, none)`; with `α = 0` neither is, so it is `G.questionLaw` mapped by `some × some`.
-/

namespace Cslib.Complexity.PCP.TwoProverGame

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]

private theorem anchorCoin_one : anchorCoin 1 ⟨zero_le_one, le_rfl⟩ = PMF.pure true := by
  ext b
  cases b <;> simp [anchorCoin, PMF.pure_apply]

private theorem anchorCoin_zero : anchorCoin 0 ⟨le_rfl, zero_le_one⟩ = PMF.pure false := by
  ext b
  cases b <;> simp [anchorCoin, PMF.pure_apply]

/-- With `α = 1` both questions are replaced by the anchor. -/
example (G : TwoProverGame X Y A B) :
    (anchoredGame G 1 ⟨zero_le_one, le_rfl⟩).questionLaw = PMF.pure (none, none) := by
  simp only [anchoredGame, anchorCoin_one, PMF.pure_bind, PMF.pure_map, ite_true]
  exact PMF.bind_const _ _

/-- With `α = 0` neither question is replaced. -/
example (G : TwoProverGame X Y A B) :
    (anchoredGame G 0 ⟨le_rfl, zero_le_one⟩).questionLaw =
      G.questionLaw.map fun q => (some q.1, some q.2) := by
  simp only [anchoredGame, anchorCoin_zero, PMF.pure_bind, PMF.pure_map, Bool.false_eq_true,
    ite_false]
  rw [← PMF.bind_pure_comp]
  rfl

/-- The anchored referee accepts whenever a question is the anchor. -/
example (G : TwoProverGame X Y A B) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (y : Option Y)
    (a : A) (b : B) : (anchoredGame G α hα).accept none y a b = true := by
  cases y <;> rfl

end Cslib.Complexity.PCP.TwoProverGame
