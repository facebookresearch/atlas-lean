/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SubwordLogic

open FirstOrder FirstOrder.SubwordLogic
open NamedFormula

namespace SubwordLogicTest

private def basicBelow (x y : List Bool) : (basicLanguage Bool).Sentence :=
  Language.Relations.formula₂ (L := basicLanguage Bool) SubwordRelation.below
    (Language.Constants.term x) (Language.Constants.term y)

-- The middle letter can be deleted, but letters cannot be reordered.
example : basicBelow [false, false] [false, true, false] ∈ basicTruth Bool := by
  change List.Sublist [false, false] [false, true, false]
  decide

example : basicBelow [false, true] [true, false] ∉ basicTruth Bool := by
  change ¬ List.Sublist [false, true] [true, false]
  decide

private abbrev Formula := NamedFormula pureLanguage Nat
private def atom : Formula := .equal (.var 0) (.var 1)
private def someAtom : Formula := .ex 0 atom
private def allAtom : Formula := .all 0 atom
private def shadowed : Formula := .all 0 someAtom

example : shadowed.IsFiniteVariable 2 := by
  change shadowed.names.card ≤ 2
  decide

example : ¬ shadowed.IsFiniteVariable 1 := by
  change ¬ shadowed.names.card ≤ 1
  decide

-- Even a vacuous quantifier has a variable name in the written formula.
example : ¬ (NamedFormula.all 2 shadowed).IsFiniteVariable 2 := by
  change ¬ (NamedFormula.all 2 shadowed).names.card ≤ 2
  decide

example : atom.InFragment .sigma 0 := trivial
example : atom.InFragment .pi 0 := trivial
example : someAtom.InFragment .sigma 1 := ⟨Nat.zero_lt_succ 0, trivial⟩
example : allAtom.InFragment .pi 1 := ⟨Nat.zero_lt_succ 0, trivial⟩
example : ¬ someAtom.InFragment .sigma 0 := fun h ↦ Nat.lt_irrefl 0 h.1
example : ¬ someAtom.InFragment .pi 1 := fun h ↦ (by decide : ¬ (2 : Nat) ≤ 1) h.1
example : ¬ allAtom.InFragment .sigma 1 := fun h ↦ (by decide : ¬ (2 : Nat) ≤ 1) h.1

-- Quantifiers inside a conjunction need not be moved to a prenex prefix.
example : (NamedFormula.and someAtom (.all 0 (.neg atom))).InFragment .sigma 2 :=
  ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩

example : shadowed.InFragment .pi 2 := ⟨by decide, by decide, trivial⟩
example : ¬ shadowed.InFragment .pi 1 := fun h ↦ (by decide : ¬ (2 : Nat) ≤ 1) h.2.1

-- The second name stays free when the first name is bound twice.
example : shadowed.toFormula.freeVarFinset = {1} := by decide

local instance : pureLanguage.Structure (List Bool) :=
  wordStructure (Empty.elim : Empty → List Bool)

-- The innermost existential can always choose the given value of the free name.
example : shadowed.toFormula.Realize (fun _ ↦ ([] : List Bool)) := by
  simp [shadowed, someAtom, atom, toFormula, bindName, Language.Formula.Realize]
  intro _
  exact ⟨[], rfl⟩

-- In the language without constants the empty word is still definable as a minimum.
private def minimumExists : pureLanguage.Sentence :=
  let r : pureLanguage.BoundedFormula Empty 2 :=
    Language.BoundedFormula.rel SubwordRelation.below ![.var (.inr 0), .var (.inr 1)]
  r.all.ex

example : minimumExists ∈ pureTruth Bool := by
  change minimumExists.Realize (List Bool)
  unfold minimumExists Language.Sentence.Realize Language.Formula.Realize
  exact Language.BoundedFormula.realize_ex.mpr ⟨[], fun _ ↦ List.nil_sublist _⟩

private def below (a b : Nat) : Formula := .rel SubwordRelation.below ![.var a, .var b]

-- Negation changes the initial polarity.
example : ¬ (NamedFormula.neg someAtom).InFragment .sigma 1 := by
  simp [someAtom, atom, InFragment, Prefix.dual]

example : (NamedFormula.neg someAtom).InFragment .pi 1 := by
  simp [someAtom, atom, InFragment, Prefix.dual]

example : ¬ (NamedFormula.and atom allAtom).InFragment .sigma 1 := by
  simp [atom, allAtom, InFragment]

example : (below 0 1).InFragment .sigma 0 := by simp [below, InFragment]
example : ¬ allAtom.InFragment .pi 0 := by simp [allAtom, InFragment]
example : (NamedFormula.ex 1 someAtom).InFragment .sigma 1 := by simp [someAtom, atom, InFragment]

-- An opposite-kind quantifier consumes one level and switches the fragment of the body.
example : (NamedFormula.ex 0 (.all 1 atom)).InFragment .sigma 2 := by
  simp [atom, InFragment]

example : ¬ (NamedFormula.ex 0 (.all 1 someAtom)).InFragment .sigma 2 := by
  simp [someAtom, atom, InFragment]

example : ¬ (NamedFormula.all 0 (.ex 1 allAtom)).InFragment .pi 2 := by
  simp [allAtom, atom, InFragment]

-- Karandikar and Schnoebelen, §2: `∀x ∃y (x ⊑ y ∧ ∃x ¬(x ⊑ y))` lies in `Π₂` and `FO²`.
private def sourceExample : Formula :=
  .all 0 (.ex 1 (.and (below 0 1) (.ex 0 (.neg (below 0 1)))))

example : sourceExample.InFragment .pi 2 := by simp [sourceExample, below, InFragment]
example : ¬ sourceExample.InFragment .pi 1 := by simp [sourceExample, below, InFragment]
example : sourceExample.IsFiniteVariable 2 := by
  change sourceExample.names.card ≤ 2
  decide

example : (NamedFormula.neg atom).names = {0, 1} := by decide
example : (NamedFormula.and atom (.equal (.var 2) (.var 2))).names = {0, 1, 2} := by decide
example : (below 0 3).names = {0, 3} := by decide

-- Test realization separately for universality, negation, conjunction and the subword relation.
example : ¬ (NamedFormula.all 0 atom : Formula).toFormula.Realize (fun _ ↦ ([] : List Bool)) := by
  intro h
  have hfalse : ([true] : List Bool) = [] := h [true]
  exact absurd hfalse (by decide)

example : (NamedFormula.neg atom : Formula).toFormula.Realize
    (fun n ↦ if n = 0 then ([] : List Bool) else [true]) := by
  change ¬ ([] : List Bool) = [true]
  decide

example : ¬ (NamedFormula.and atom (.neg atom) : Formula).toFormula.Realize
    (fun _ ↦ ([] : List Bool)) := by
  intro h
  rw [toFormula, Language.Formula.realize_inf, toFormula, Language.Formula.realize_not] at h
  exact h.2 h.1

example : ¬ (below 0 1).toFormula.Realize
    (fun n ↦ if n = 0 then ([true, false] : List Bool) else [false]) := by
  change ¬ List.Sublist [true, false] [false]
  decide

private def allBelow : pureLanguage.Sentence :=
  (Language.BoundedFormula.rel SubwordRelation.below ![.var (.inr 0), .var (.inr 1)] :
    pureLanguage.BoundedFormula Empty 2).all.all

example : allBelow ∉ pureTruth Bool := by
  change ¬ allBelow.Realize (List Bool)
  intro h
  have hfalse : List.Sublist [true] [] := h [true] []
  exact absurd hfalse (by decide)

-- A two-letter alphabet has incomparable singleton words, unlike a one-letter alphabet.
private def incomparableExists : pureLanguage.Sentence :=
  let r : pureLanguage.BoundedFormula Empty 2 :=
    Language.BoundedFormula.rel SubwordRelation.below ![.var (.inr 0), .var (.inr 1)]
  let s : pureLanguage.BoundedFormula Empty 2 :=
    Language.BoundedFormula.rel SubwordRelation.below ![.var (.inr 1), .var (.inr 0)]
  (r.not ⊓ s.not).ex.ex

example : incomparableExists ∈ pureTruth Bool := by
  change incomparableExists.Realize (List Bool)
  unfold incomparableExists Language.Sentence.Realize Language.Formula.Realize
  refine Language.BoundedFormula.realize_ex.mpr ⟨[true], ?_⟩
  refine Language.BoundedFormula.realize_ex.mpr ⟨[false], ?_⟩
  rw [Language.BoundedFormula.realize_inf]
  exact ⟨by change ¬ List.Sublist [true] [false]; decide,
    by change ¬ List.Sublist [false] [true]; decide⟩

end SubwordLogicTest
