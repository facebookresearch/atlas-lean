/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FlippingCoins
import Mathlib.Tactic

/-!
**A half-valued row and the terminal exception.**
For three coins, the row $101$ has the exact option tree of the dyadic number $1/2$:
its Left option is the zero row and its Right option is $110$, with cut $\{0\mid\}=1$.
An all-zero row of any natural length is a win for the second player, not an unconditional
Left win. A four-coin row with three ones tests the first-bit branch.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §§1–3, for the rules, number cuts and outcomes; these tests are proved here.
-/

namespace MathlibExtTest.GameTheory.FlippingCoins

open MathlibExt.GameTheory.FlippingCoins

private abbrev halfRow : Finset (Fin 3) := {0, 2}
private abbrev oneRow : Finset (Fin 3) := {0, 1}

private instance {n : ℕ} (a b : Finset (Fin n)) : Decidable (LeftMove a b) := by
  unfold LeftMove; infer_instance

private instance {n : ℕ} (a b : Finset (Fin n)) : Decidable (RightMove a b) := by
  unfold RightMove; infer_instance

-- Exact cuts, not just a classification by sign.
example : ∀ t : Finset (Fin 3), (LeftMove halfRow t ↔ t = ∅) ∧
    (RightMove halfRow t ↔ t = oneRow) ∧ (LeftMove oneRow t ↔ t = ∅) ∧
    ¬ RightMove oneRow t ∧ ¬ LeftMove ∅ t ∧ ¬ RightMove ∅ t := by decide

example : (GameLE ∅ halfRow ∧ ¬ GameLE halfRow ∅) ∧
    (GameLE halfRow oneRow ∧ ¬ GameLE oneRow halfRow) :=
  ⟨(option_bounds halfRow).1 _ (by decide), (option_bounds halfRow).2 _ (by decide)⟩

example (n : ℕ) : ¬ LeftWins (∅ : Finset (Fin n)) true ∧ LeftWins (∅ : Finset (Fin n)) false := by
  rw [(leftWins_turns _).1, (leftWins_turns _).2]; simp [LeftMove, RightMove]

example : LeftWins ({0, 2, 3} : Finset (Fin 4)) true ∧
    LeftWins ({0, 2, 3} : Finset (Fin 4)) false :=
  left_wins_both _ (by decide) (Or.inr ⟨0, by decide, rfl⟩)

end MathlibExtTest.GameTheory.FlippingCoins
