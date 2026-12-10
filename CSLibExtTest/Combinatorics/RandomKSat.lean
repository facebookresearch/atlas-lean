/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomKSat

@[expose] public section

namespace CSLibExtTest.RandomKSat

open Cslib.Combinatorics.RandomKSat

-- The empty formula is unique and satisfiable, even with too few variables for a clause.
example : properSatProb 2 3 0 = 1 := by
  have hAll : Fintype.card (Formula 2 3 0) = 1 := by decide
  have hSat : Fintype.card {F : Formula 2 3 0 // Satisfiable F} = 1 := by decide
  norm_num [properSatProb_eq_card_ratio, hAll, hSat]

-- No nonempty formula can be formed when there are fewer variables than literals.
example : properSatProb 2 3 1 = 0 := by
  have hAll : Fintype.card (Formula 2 3 1) = 0 := by decide
  norm_num [properSatProb_eq_card_ratio, hAll]

-- At width zero there is one clause (the empty clause), but it is unsatisfiable.
example : properSatProb 1 0 1 = 0 := by
  have hAll : Fintype.card (Formula 1 0 1) = 1 := by decide
  have hSat : Fintype.card {F : Formula 1 0 1 // Satisfiable F} = 0 := by decide
  norm_num [properSatProb_eq_card_ratio, hAll, hSat]

-- The four ordered pairs of unit clauses on one variable include both repeated draws.
-- Only the two pairs with equal signs have a common satisfying assignment.
example : properSatProb 1 1 2 = 1 / 2 := by
  have hAll : Fintype.card (Formula 1 1 2) = 4 := by decide
  have hSat : Fintype.card {F : Formula 1 1 2 // Satisfiable F} = 2 := by decide
  norm_num [properSatProb_eq_card_ratio, hAll, hSat]

-- There are three supports with four sign patterns each, and both draws can be any clause.
example : Fintype.card (Formula 3 2 2) = 144 := by
  have hClause : Fintype.card (ProperClause 3 2) = 12 := by decide
  norm_num [Fintype.card_fun, hClause, Fintype.card_fin]

private def mixedClause : ProperClause 4 3 :=
  ⟨![some false, some true, none, some false], by decide⟩

-- Satisfy the clause using only a negative literal, then using only a positive one.
example : ClauseSat ![false, false, false, true] mixedClause := by decide
example : ClauseSat ![true, true, false, true] mixedClause := by decide

-- Giving a variable with no literal the value `false` does not satisfy the clause.
example : ¬ClauseSat ![true, false, false, true] mixedClause := by decide

example : (clauseEquiv 4 3 mixedClause).1.val = {0, 1, 3} := by decide
example : (clauseEquiv 4 3 mixedClause).2 ⟨0, by decide⟩ = false := by decide
example : (clauseEquiv 4 3 mixedClause).2 ⟨1, by decide⟩ = true := by decide

-- Each of the eight sign patterns on three variables gives a satisfiable one-clause formula.
example : properSatProb 3 3 1 = 1 := by
  have hAll : Fintype.card (Formula 3 3 1) = 8 := by decide
  have hSat : Fintype.card {F : Formula 3 3 1 // Satisfiable F} = 8 := by decide
  norm_num [properSatProb_eq_card_ratio, hAll, hSat]

-- A client can use the same probability as the canonical random 3-SAT API.
example : properSatProb 4 3 2 = CSLibExt.Combinatorics.RandomThreeSat.satProb 4 2 :=
  properSatProb_three 4 2

end CSLibExtTest.RandomKSat
