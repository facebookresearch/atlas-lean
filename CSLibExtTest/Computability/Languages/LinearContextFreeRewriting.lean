/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.Yields
import CSLibExt.Computability.Languages.LinearContextFreeRewriting

/-! # Tests for typed tuple substitutions and an exact LCFRS language -/

namespace Cslib.Language.LCFRS

private abbrev binaryChildren : Fin 2 → Unit := fun _ => ()
private abbrev unitWidth : Unit → ℕ := fun _ => 1
private abbrev BinaryPosition := Position unitWidth binaryChildren

private abbrev reverseChildren : Rule Bool unitWidth where
  lhs := ()
  arity := 2
  child := binaryChildren
  output := fun _ => [.inr ⟨1, 0⟩, .inr ⟨0, 0⟩]
  linear := by
    constructor
    · decide +kernel
    · rintro ⟨i, j⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have h : i = 0 ∨ i = 1 := by
        have hi := i.isLt
        by_cases hi₀ : i.val = 0
        · exact Or.inl (Fin.ext hi₀)
        · exact Or.inr (Fin.ext (by change i.val = 1; omega))
      rcases h with rfl | rfl <;> decide +kernel

-- Both child occurrences have the same nonterminal but contribute different words.
example : reverseChildren.apply (fun i _ => if i = 0 then [false] else [true]) 0 =
    [true, false] := rfl

private def duplicatedChild : Fin 1 → List (Bool ⊕ BinaryPosition) :=
  fun _ => [.inr ⟨0, 0⟩, .inr ⟨0, 0⟩]

-- Using the same component twice is not linear, even though both entries are well-typed.
example : ¬ (positions duplicatedChild).Nodup := by decide +kernel

-- The same pattern also omits the component of child occurrence 1.
example : (⟨1, 0⟩ : BinaryPosition) ∉ positions duplicatedChild := by decide +kernel

example : [] ∈ fourBlockGrammar.language :=
  (mem_fourBlockGrammar_language_iff _).mpr ⟨0, rfl⟩

example : [0, 0, 1, 1, 2, 2, 3, 3] ∈ fourBlockGrammar.language :=
  (mem_fourBlockGrammar_language_iff _).mpr ⟨2, rfl⟩

-- The same counts in the wrong order are insufficient.
example : [0, 1, 2, 3, 0, 1, 2, 3] ∉ fourBlockGrammar.language := by
  intro h
  obtain ⟨n, hw⟩ := (mem_fourBlockGrammar_language_iff _).mp h
  have hl := congrArg List.length hw
  simp only [fourBlockWord, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at hl
  have hn : n = 2 := by omega
  subst n
  exact (by decide +kernel : ([0, 1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) ≠ fourBlockWord 2) hw

private abbrev nullary : Rule Bool unitWidth where
  lhs := ()
  arity := 0
  child := Fin.elim0
  output := fun _ => [.inl true]
  linear := ⟨by decide +kernel, fun p => Fin.elim0 p.1⟩

private abbrev nullaryGrammar : Grammar Bool Unit where
  finiteTerminals := inferInstance
  finiteNonterminals := inferInstance
  fanOut := unitWidth
  fanOut_pos := fun _ => Nat.zero_lt_one
  start := ()
  start_fanOut := rfl
  rules := [nullary]

-- A nullary production still forces its output into every closed family.
example : ¬ nullaryGrammar.Closed (fun _ => ∅) := by
  intro closed
  exact closed nullary (List.mem_singleton_self _) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)

example : IsLCFRS {w | ∃ n, w = fourBlockWord n} := by
  refine ⟨Bool, fourBlockGrammar, ?_⟩
  ext w
  exact mem_fourBlockGrammar_language_iff w

private def epsilonRule : ContextFreeRule Bool Unit := ⟨(), []⟩

private abbrev epsilonCFG : ContextFreeGrammar Bool := ⟨Unit, (), {epsilonRule}⟩

example : (Grammar.ofContextFree epsilonCFG).fanOut () = 1 :=
  Grammar.ofContextFree_fanOut epsilonCFG ()

example : (Grammar.ofContextFree epsilonCFG).start = () :=
  Grammar.ofContextFree_start epsilonCFG

example : (Rule.ofContextFree epsilonRule).lhs = () :=
  Rule.ofContextFree_lhs epsilonRule

example : fourBlockGrammar.fanOut true = 2 := fourBlockGrammar_fanOut_true

-- Empty right-hand sides become constant one-component tuple rules, not missing rules.
example : [] ∈ (Grammar.ofContextFree epsilonCFG).language := by
  rw [Grammar.ofContextFree_language, Cslib.Language.mem_language_iff_yields]
  exact Cslib.Language.yields_of_rule (r := epsilonRule) (by simp [epsilonCFG]) .nil

example : [true] ∉ (Grammar.ofContextFree epsilonCFG).language := by
  rw [Grammar.ofContextFree_language]
  have h : Cslib.Language.IsValuation epsilonCFG (fun _ => (1 : Language Bool)) := by
    intro r hr
    change r ∈ ({epsilonRule} : Finset _) at hr
    obtain rfl := Finset.mem_singleton.mp hr
    change Cslib.Language.evalForm (fun _ : Unit => (1 : Language Bool)) [] ≤ 1
    rw [Cslib.Language.evalForm_nil]
  exact fun hw => List.cons_ne_nil _ _ ((Language.mem_one _).mp
    (Cslib.Language.language_le_of_valuation h hw))

end Cslib.Language.LCFRS
