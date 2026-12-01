/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.PrenexReduction

open FirstOrder FirstOrder.Language

namespace PrenexReductionTest

open PrenexFormula

local instance : Language.empty.Structure Bool := Language.emptyStructure
local instance : Language.empty.Structure Empty := Language.emptyStructure

/-- This operand ignores its innermost variable but uses the outer bound variable. -/
private def outerConstraint : PrenexFormula Language.empty Unit 1 :=
  .quant .all (.equal (.var (.inr 0)) (.var (.inl ())))

-- Distinguish the original bound variable (false) from the inserted one (true), even below
-- an existing quantifier. Reading the inserted variable instead would make this false.
example : outerConstraint.weaken.Holds (fun _ : Unit ↦ false)
    (Fin.snoc (fun _ : Fin 1 ↦ false) true) := by
  rw [holds_weaken]
  simp [outerConstraint, Holds, PrenexQuantifier.Holds, Term.realize]

private abbrev Formula := PrenexFormula Language.empty Empty

private def selfEquality : Formula 1 := .equal (.var (.inr 0)) (.var (.inr 0))

-- Pulling a universal antecedent out of an implication introduces an existential.
example : Step (.imp (.quant .all selfEquality) .bot : Formula 0)
    (.quant .ex (.imp selfEquality (.weaken .bot))) :=
  Step.impLeft .all selfEquality .bot

private def expanded : Formula 1 :=
  .conj (.imp selfEquality selfEquality) (.imp selfEquality selfEquality)

private def input : Formula 0 := .neg (.quant .all (.iff selfEquality selfEquality))

private def output : Formula 0 := .quant .ex (.neg expanded)

-- A rewrite under both a negation and a binder, followed by a root rewrite.
private theorem twoSteps : Relation.ReflTransGen Step input output :=
  .tail (.single (.inNeg (.inQuant (.expandIff selfEquality selfEquality))))
    (.pushNeg .all expanded)

example : output.IsPrenex := .quant (.matrix (by simp [expanded, selfEquality, IsQuantifierFree]))

example : ¬ input.Holds (M := Bool) Empty.elim Fin.elim0 := by
  rw [holds_iff_of_prenex_reduction twoSteps]
  simp [output, expanded, Holds, PrenexQuantifier.Holds]

-- The same sequence preserves truth when read as Mathlib bounded formulas.
example : input.toBoundedFormula.Realize (M := Bool) Empty.elim Fin.elim0 ↔
    output.toBoundedFormula.Realize (M := Bool) Empty.elim Fin.elim0 :=
  realize_iff_of_prenex_reduction twoSteps Empty.elim Fin.elim0

-- The right disjunct is true even over an empty structure; putting it under the existential
-- yields false. This exhibits why the soundness theorem assumes nonempty universes.
example :
    (.disj (.quant .ex .bot) (.neg .bot) : Formula 0).Holds (M := Empty) Empty.elim Fin.elim0 ∧
      ¬ (.quant .ex (.disj .bot (weaken (.neg .bot))) : Formula 0).Holds
        (M := Empty) Empty.elim Fin.elim0 := by
  refine ⟨Or.inr (fun h ↦ h), ?_⟩
  rintro ⟨x, _⟩
  exact x.elim

end PrenexReductionTest
