/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.SelfiesChainGrammar

/-!
# Tests for the SELFIES chain-derivation grammar

Focused checks of `selfies_chain_grammar_wanted` on a concrete non-degenerate instance:
two atom types with budgets `0` and `2`, and three atom spellings where two spellings share
one type. The tests compute the selected productions for every combination of start versus
continuation nonterminal and zero versus positive budget, every `BondPart.demote` branch,
both `renderAtom` branches, and the budget, counting, determinism, stopped-execution and
generation corollaries of the theorem.

Source: Alston Lo et al., *Recent advances in the self-referencing embedded strings
(SELFIES) library*, Digital Discovery 2 (2023), 897–908, §§3.2–3.3, equations (8)–(13),
[doi:10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c). This is the later library
chain grammar, not the different supplementary production system of the 2020 paper.
-/

namespace DomainsTest.Chemistry.SelfiesChainGrammar

open Domains.Chemistry.Cheminformatics.SelfiesChainGrammarWanted

/-- Two atom types: a zero-budget type and a type with budget `2`. -/
private def testν : Bool → ℕ
  | false => 0
  | true => 2

/-- Three atom spellings over two types: spelling `0` has the zero-budget type while
spellings `1` and `2` share the positive-budget type. -/
private def testTypeOf : Fin 3 → Bool := fun i => i.val != 0

/-- Atom parts exercising both `renderAtom` branches: `"He"` and `"Se"` render bracketed
while `"C"` belongs to the organic subset and renders bare. -/
private def testName : Fin 3 → String :=
  fun i => if i.val = 0 then "He" else if i.val = 1 then "C" else "Se"

/-- Erase a symbol to its nonterminal index for computation: `none` for terminals, `some 0`
for the start symbol `S` and `some (j + 1)` for `X_(j+1)`. -/
private def ntIndex (s : Symbol Char (Nonterminal 2)) : Option ℕ :=
  match s with
  | .terminal _ => none
  | .nonterminal n =>
    match n with
    | none => some 0
    | some j => some (j.val + 1)

/-- The largest budget of the test instance is `2`. -/
private theorem test_maxBudget : maxBudget testν = 2 := by decide

/-- The two positive-budget spellings share one atom type. -/
private theorem test_spellings_share_type :
    testTypeOf ⟨1, by decide⟩ = testTypeOf ⟨2, by decide⟩ := rfl

/-- The two spellings sharing a type have distinct atom parts. -/
private theorem test_spellings_distinct_names :
    testName ⟨1, by decide⟩ = "C" ∧ testName ⟨2, by decide⟩ = "Se" := by decide

/-- The test grammar has three nonterminals: `S`, `X_1` and `X_2`. -/
private theorem test_card_nonterminal : Fintype.card (Nonterminal (maxBudget testν)) = 3 := by
  decide

/-- The largest budget is attained at the positive-budget type. -/
private theorem test_budget_attained : maxBudget testν = testν true := by decide

/-- Both test budgets satisfy the theorem's budget bound. -/
private theorem test_budgets_le :
    testν false ≤ maxBudget testν ∧ testν true ≤ maxBudget testν :=
  ⟨(selfies_chain_grammar_wanted testν testTypeOf testName).1 _,
    (selfies_chain_grammar_wanted testν testTypeOf testName).1 _⟩

/-- The nonterminal count of the test grammar, through the theorem's counting conjunct. -/
private theorem test_card_from_theorem : Fintype.card (Nonterminal (maxBudget testν)) = 3 := by
  have hC3 := (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.1
  rw [hC3, test_maxBudget]

/-- Start production with a positive-budget atom: the atom plus the `X_2` continuation. -/
private theorem test_start_positive :
    (selectedRule testν testTypeOf testName none (.implicit, ⟨1, by decide⟩)).output.map
      ntIndex = [none, some 2] := by decide

/-- Start production with a zero-budget atom: the atom is emitted with no continuation. -/
private theorem test_start_zero_budget :
    (selectedRule testν testTypeOf testName none (.double, ⟨0, by decide⟩)).output.map
      ntIndex = [none, none, none, none] := by decide

/-- Continuation production with a zero-budget atom at `X_1`: the empty production. -/
private theorem test_continuation_zero_first :
    (selectedRule testν testTypeOf testName (some ⟨0, by decide⟩)
      (.double, ⟨0, by decide⟩)).output = [] := by decide

/-- Continuation production with a zero-budget atom at `X_2`: the empty production,
independently of the bond part. -/
private theorem test_continuation_zero_second :
    (selectedRule testν testTypeOf testName (some ⟨1, by decide⟩)
      (.backward, ⟨0, by decide⟩)).output = [] := by decide

/-- Continuation production demoting a double bond to order `2`: the `=` spelling is kept
and the continuation is empty since the budget is spent. -/
private theorem test_continuation_demote_kept :
    (selectedRule testν testTypeOf testName (some ⟨1, by decide⟩)
      (.double, ⟨1, by decide⟩)).output =
      [.terminal '=', .terminal 'C'] := by decide

/-- Continuation production demoting a triple bond to order `2 ≠ 3`: the fallback `=`
spelling is used and the continuation is empty. -/
private theorem test_continuation_demote_fallback :
    (selectedRule testν testTypeOf testName (some ⟨1, by decide⟩)
      (.triple, ⟨1, by decide⟩)).output =
      [.terminal '=', .terminal 'C'] := by decide

/-- Continuation production with a directional bond at unchanged order: the `/` spelling is
preserved and the `X_1` continuation remains. -/
private theorem test_continuation_forward :
    (selectedRule testν testTypeOf testName (some ⟨0, by decide⟩)
      (.forward, ⟨1, by decide⟩)).output =
      [.terminal '/', .terminal 'C', .nonterminal (some ⟨0, by decide⟩)] := by decide

/-- Continuation production with an implicit bond: no bond symbol with `X_1` remaining. -/
private theorem test_continuation_implicit :
    (selectedRule testν testTypeOf testName (some ⟨1, by decide⟩)
      (.implicit, ⟨1, by decide⟩)).output.map ntIndex = [none, some 1] := by decide

/-- Demoting a directional bond to its own order keeps its spelling. -/
private theorem test_demote_forward : BondPart.demote .forward 1 = ['/'] := by decide

/-- Demoting a double bond to its own order keeps its spelling. -/
private theorem test_demote_double : BondPart.demote .double 2 = ['='] := by decide

/-- Demoting a triple bond to order `2` uses the fallback spelling. -/
private theorem test_demote_triple_fallback : BondPart.demote .triple 2 = ['='] := by decide

/-- Demoting a double bond to order `1` erases the bond symbol. -/
private theorem test_demote_double_erased : BondPart.demote .double 1 = [] := by decide

/-- The bond orders used by demotion and the productions. -/
private theorem test_bond_orders :
    BondPart.order .forward = .single ∧
      BondPart.order .double = .double ∧ BondPart.order .triple = .triple := by decide

/-- The theorem's production bound on a concrete start production. -/
private theorem test_rule_bound :
    (nonterminals
      (selectedRule testν testTypeOf testName none (.implicit, ⟨1, by decide⟩)).output).length ≤
      1 :=
  (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.1 _ _

/-- Queue steps from a concrete configuration are deterministic. -/
private theorem test_queue_deterministic (c₁ c₂ :
    List (BondPart × Fin 3) × List (Symbol Char (Nonterminal (maxBudget testν))))
    (h₁ : QueueStep testν testTypeOf testName ([(.implicit, ⟨1, by decide⟩)],
      [.nonterminal none]) c₁)
    (h₂ : QueueStep testν testTypeOf testName ([(.implicit, ⟨1, by decide⟩)],
      [.nonterminal none]) c₂) : c₁ = c₂ :=
  (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.2.2.1 _ _ _ h₁ h₂

/-- The first queued atom emits `C` and the `X_2` continuation. -/
private theorem test_queue_first_step :
    QueueStep testν testTypeOf testName
      ([(.implicit, ⟨1, by decide⟩), (.double, ⟨0, by decide⟩)], [.nonterminal none])
      ([(.double, ⟨0, by decide⟩)], [.terminal 'C', .nonterminal (some ⟨1, by decide⟩)]) := by
  apply QueueStep.pop (n := none)
  · rfl
  · have hr := ContextFreeRule.rewrites_of_exists_parts
      (selectedRule testν testTypeOf testName none (.implicit, ⟨1, by decide⟩)) [] []
    convert hr using 1 <;> decide

/-- The zero-budget atom erases `X_2`, leaving `C` and an empty queue. -/
private theorem test_queue_second_step :
    QueueStep testν testTypeOf testName
      ([(.double, ⟨0, by decide⟩)], [.terminal 'C', .nonterminal (some ⟨1, by decide⟩)])
      ([], [.terminal 'C']) := by
  apply QueueStep.pop (n := some ⟨1, by decide⟩)
  · rfl
  · have hr := ContextFreeRule.rewrites_of_exists_parts
      (selectedRule testν testTypeOf testName (some ⟨1, by decide⟩)
        (.double, ⟨0, by decide⟩)) [.terminal 'C'] []
    convert hr using 1 <;> decide

/-- The two-symbol queue reaches the concrete terminal word `C`. -/
private theorem test_queue_execution :
    Relation.ReflTransGen (QueueStep testν testTypeOf testName)
      ([(.implicit, ⟨1, by decide⟩), (.double, ⟨0, by decide⟩)], [.nonterminal none])
      ([], [.terminal 'C']) :=
  (Relation.ReflTransGen.single test_queue_first_step).trans
    (Relation.ReflTransGen.single test_queue_second_step)

/-- The concrete result is stopped because its queue is empty. -/
private theorem test_queue_result_stopped :
    Stopped (([], [.terminal 'C']) :
      List (BondPart × Fin 3) × List (Symbol Char (Nonterminal (maxBudget testν)))) :=
  Or.inl rfl

/-- The theorem identifies `C` with an empty queue as the unique stopped result. -/
private theorem test_queue_result_unique (c :
    List (BondPart × Fin 3) × List (Symbol Char (Nonterminal (maxBudget testν))))
    (hc : Relation.ReflTransGen (QueueStep testν testTypeOf testName)
      ([(.implicit, ⟨1, by decide⟩), (.double, ⟨0, by decide⟩)], [.nonterminal none]) c)
    (hs : Stopped c) : c = ([], [.terminal 'C']) := by
  obtain ⟨d, _, hd⟩ :=
    (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.2.2.2.1
      [(.implicit, ⟨1, by decide⟩), (.double, ⟨0, by decide⟩)]
  exact (hd c ⟨hc, hs⟩).trans (hd _ ⟨test_queue_execution, test_queue_result_stopped⟩).symm

/-- A zero-budget start atom emits `[He]` while another queued atom remains. -/
private theorem test_queue_no_nonterminal_step :
    QueueStep testν testTypeOf testName
      ([(.double, ⟨0, by decide⟩), (.implicit, ⟨1, by decide⟩)], [.nonterminal none])
      ([(.implicit, ⟨1, by decide⟩)],
        [.terminal '[', .terminal 'H', .terminal 'e', .terminal ']']) := by
  apply QueueStep.pop (n := none)
  · rfl
  · have hr := ContextFreeRule.rewrites_of_exists_parts
      (selectedRule testν testTypeOf testName none (.double, ⟨0, by decide⟩)) [] []
    convert hr using 1 <;> decide

/-- The execution stops with a nonempty queue because `[He]` has no nonterminal. -/
private theorem test_queue_nonempty_stopped :
    Relation.ReflTransGen (QueueStep testν testTypeOf testName)
      ([(.double, ⟨0, by decide⟩), (.implicit, ⟨1, by decide⟩)], [.nonterminal none])
      ([(.implicit, ⟨1, by decide⟩)],
        [.terminal '[', .terminal 'H', .terminal 'e', .terminal ']']) ∧
    Stopped (([(.implicit, ⟨1, by decide⟩)],
      [.terminal '[', .terminal 'H', .terminal 'e', .terminal ']']) :
      List (BondPart × Fin 3) × List (Symbol Char (Nonterminal (maxBudget testν)))) ∧
    ([(.implicit, ⟨1, by decide⟩)] : List (BondPart × Fin 3)) ≠ [] :=
  ⟨Relation.ReflTransGen.single test_queue_no_nonterminal_step, Or.inr rfl, by decide⟩

/-- A concrete two-symbol queue has a unique stopped execution. -/
private theorem test_stopped_two_queue : ∃! c,
    Relation.ReflTransGen (QueueStep testν testTypeOf testName)
      ([(.implicit, ⟨1, by decide⟩), (.double, ⟨0, by decide⟩)], [.nonterminal none]) c ∧
      Stopped c :=
  (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.2.2.2.1 _

/-- Queue results from a concrete start are generated by the test grammar. -/
private theorem test_queue_results_generated (c :
    List (BondPart × Fin 3) × List (Symbol Char (Nonterminal (maxBudget testν))))
    (h : Relation.ReflTransGen (QueueStep testν testTypeOf testName)
      ([(.implicit, ⟨1, by decide⟩)], [.nonterminal none]) c) :
    (chainGrammar testν testTypeOf testName).Generates c.2 :=
  (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.2.2.2.2 _ _ h

/-- Every form generated by the test grammar lists at most one nonterminal. -/
private theorem test_generates_bound
    (w : List (Symbol Char (chainGrammar testν testTypeOf testName).NT))
    (hw : (chainGrammar testν testTypeOf testName).Generates w) :
    (nonterminals w).length ≤ 1 :=
  (selfies_chain_grammar_wanted testν testTypeOf testName).2.2.2.2.1 _ hw

end DomainsTest.Chemistry.SelfiesChainGrammar
