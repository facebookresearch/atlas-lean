/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.RochetLottery
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Check the conditioning law and the cost of repeating a type

The first example uses the actual joint mass table. The second evaluates the two orientations
of a three-type lottery cycle and shows why revisiting a type is not a zero-cost operation.
-/

namespace AtlasTeaching.Auctions.FiniteExpectations

open MathlibExt.GameTheory.MechanismDesign.RochetLottery

private noncomputable def mass (own rival : Bool) : ℝ := if own = rival then 2/5 else 1/10
private noncomputable def win (rival : Bool) : ℝ := if rival then 1/2 else 1

-- The own report is high. An equal high report by the rival splits the item. Normalizing
-- the high row is essential; taking the rival's unconditional marginal gives a different answer.
example : (∑ i : Bool, ∑ j : Bool, mass i j) = 1 ∧
    (∑ j : Bool, mass true j * win j) / (∑ j : Bool, mass true j) = 3/5 ∧
    (∑ j : Bool, (∑ i : Bool, mass i j) * win j) = 3/4 := by
  norm_num [Fintype.sum_bool, mass, win]

private noncomputable def prob (v : Fin 3) : ℝ := ![0,1/2,1] v

-- Types value only the sale alternative. The two coordinates are the probabilities of
-- no sale and sale, so the gross utility below is expected value before subtracting a price.
private noncomputable def gross (v w : Fin 3) : ℝ :=
  expectedValue (![0, (v.val : ℝ)] : Fin 2 → ℝ) ![1 - prob w, prob w]

private lemma gross_eq (v w : Fin 3) : gross v w = (v.val : ℝ) * prob w := by
  simp [gross, expectedValue, Fin.sum_univ_two]

-- All three-types cycles up to rotation (two orientations) and the three unordered pairs.
example : walkGain gross ![(0 : Fin 3),1,2,0] = 3/2 ∧
    walkGain gross ![(0 : Fin 3),2,1,0] = 3/2 ∧
    walkGain gross ![(0 : Fin 3),1,0] = 1/2 ∧
    walkGain gross ![(1 : Fin 3),2,1] = 1/2 ∧
    walkGain gross ![(0 : Fin 3),2,0] = 2 := by
  norm_num [walkGain, Fin.sum_univ_three, Fin.sum_univ_two, gain, gross_eq, prob]

-- Consecutive repetition contributes zero, but returning to a node after leaving it can add
-- a nonzero subcycle. Both examples use the same allocation rule and the same endpoints.
example : walkGain gross ![(0 : Fin 3),0,1,0] = 1/2 ∧
    walkGain gross ![(0 : Fin 3),1,0,1,0] = 1 := by
  norm_num [walkGain, Fin.sum_univ_three, Fin.sum_univ_four, gain, gross_eq, prob]

end AtlasTeaching.Auctions.FiniteExpectations
