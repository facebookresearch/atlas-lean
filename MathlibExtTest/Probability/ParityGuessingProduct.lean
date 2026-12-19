/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ParityGuessingProduct
import Mathlib.Tactic

/-! # Two noisy observations, discarded information, and dependent bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.1, Proposition 6.5, p. 170. The exact Bayes-success and failure
examples here are tests of the finite side-information theorem, not examples in the source.
-/

open ParityGuessingProduct Finset

private noncomputable def p (i : Fin 2) (o b : Bool) : ℝ :=
  if i = 0 then (if o = b then 3 / 8 else 1 / 8) else (if o = b then 1 / 3 else 1 / 6)

private theorem prob (i o b) : 0 ≤ p i o b := by unfold p; split_ifs <;> norm_num
private theorem norm (i : Fin 2) : ∑ o, (p i o false + p i o true) = 1 := by
  fin_cases i <;> norm_num [p, Fintype.sum_bool]

-- The bits are marginally fair. Individual optimal scores are 3/4 and 2/3; independent
-- errors cancel on parity when both local guesses are wrong. The optimum is 7/12, not 1/2.
example : IsGreatest (Set.range fun D : (Fin 2 → Bool) → Bool => ∑ o, cell p o (D o)) (7 / 12) := by
  have h := (optimal p prob norm).1
  norm_num [guessMass, Fin.prod_univ_two, Fintype.sum_bool, p] at h
  exact h

-- At a tie caused by just one fully noisy observation, either parity answer is optimal.
example (r : Fin 3 → Bool → Bool → ℝ) (o : Fin 3 → Bool)
    (h : r 1 (o 1) false = r 1 (o 1) true) : cell r o false = cell r o true :=
  ((cell_regret r o).2.mpr ⟨1, h⟩).symm

-- Dropping both observations merges opposite signed contributions in one fiber. Neither
-- constant parity guess beats 1/2, despite the improvement using both observations above.
example : IsGreatest (Set.range fun D : Unit → Bool => ∑ o, cell p o (D ())) (1 / 2) := by
  have h := (processed p prob norm (fun _ => ())).1
  have eq (F : (Fin 2 → Bool) → ℝ) : (∑ o, F o) = ∑ a : Bool, ∑ b : Bool, F ![a, b] := by
    let E := piFinTwoEquiv (fun _ => Bool)
    rw [← E.symm.sum_comp F, Fintype.sum_prod_type]; rfl
  norm_num [p, eq, Fin.prod_univ_two, Fintype.sum_bool] at h
  simpa only [eq, Fintype.sum_bool] using h

-- Dropping independence changes the answer completely. The source is a single uniform bit
-- copied twice, observed only through Unit. Each coordinate is guessed on just one of the two
-- seeds, but the constant-false parity guess works on *both* seeds.
example : (∀ (i : Fin 2) (D : Unit → Bool), #{s : Bool | D () = (![s, s] : Fin 2 → Bool) i} = 1) ∧
    (∀ s : Bool, xorBits 2 (![s, s] : Fin 2 → Bool) = false) := by decide
