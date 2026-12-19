/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.Negation.Syntax
import CSLibExt.Databases.Datalog.Negation.Grounding
import CSLibExt.Databases.Datalog.Negation.Gamma
import CSLibExt.Databases.Datalog.Negation.PositiveAgreement
import CSLibExt.Databases.Datalog.Negation.EqualityAgreement

/-!
# Tests for signed Datalog syntax

Tests for `CSLibExt.Databases.Datalog.Negation.Syntax` (safety, head
relations, edges, schema checks) and ground-level tests for
`CSLibExt.Databases.Datalog.Negation.Grounding`.
It also covers the operator parts in `CSLibExt.Databases.Datalog.Negation.Gamma`.
-/

namespace Cslib.Databases.Datalog.NegationTests

open Cslib.Databases.Datalog.Negation
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.Datalog

private abbrev Win : ℕ := 0
private abbrev Move : ℕ := 1
private abbrev Hrel : ℕ := 2
private abbrev Erel : ℕ := 3

/-- Win rule: win(x) ← move(x, y), not win(y). -/
private def winRule : SRule :=
  ⟨Win, [Term.var 0],
    [Lit.pos Move [Term.var 0, Term.var 1], Lit.neg Win [Term.var 1]]⟩

private def winProg : SProgram := [winRule]

example : SRule.Safe winRule := by decide
example : SProgram.Safe winProg := by decide
example : SProgram.IsHead winProg Win := by decide
example : ¬ SProgram.IsHead winProg Move := by decide
example : (Move, Win, Polarity.pos) ∈ SProgram.edges winProg := by decide
example : (Win, Win, Polarity.neg) ∈ SProgram.edges winProg := by decide
example : (Win, Win, Polarity.pos) ∉ SProgram.edges winProg := by decide

/-- Unsafe: head variable occurs in no positive atom. -/
private def unsafeHead : SRule :=
  ⟨Hrel, [Term.var 0], [Lit.pos Erel []]⟩

example : ¬ SRule.Safe unsafeHead := by decide

/-- Unsafe: negative-only variable occurs in no positive atom. -/
private def unsafeNeg : SRule :=
  ⟨Hrel, [], [Lit.pos Erel [Term.var 0], Lit.neg Erel [Term.var 1]]⟩

example : ¬ SRule.Safe unsafeNeg := by decide

/-- Equality-only variable passes safety. -/
private def eqOnly : SRule :=
  ⟨Hrel, [], [Lit.pos Erel [], Lit.eq (Term.var 0) (Term.var 0)]⟩

example : SRule.Safe eqOnly := by decide

example : SProgram.Safe ([] : SProgram) := by decide
example : SProgram.heads ([] : SProgram) = [] := rfl
example : SProgram.edges ([] : SProgram) = [] := rfl
example : ¬ SProgram.IsHead ([] : SProgram) Hrel := by decide

private def ar1 : ℕ → ℕ := fun _ => 1

private def wfRule : SRule :=
  ⟨Erel, [Term.var 0], [Lit.pos Erel [Term.var 0]]⟩

example : SRule.WellFormed ar1 wfRule := by decide
example : ¬ SRule.WellFormed ar1 unsafeHead := by decide
example : Lit.arOk ar1 (Lit.pos Erel []) = false := by decide

private def testSchema : Schema := ⟨{Erel}, ar1⟩

example : SRule.OverSchema testSchema wfRule := by decide
example : ¬ SRule.OverSchema testSchema unsafeHead := by decide

example : FactsWellFormed ar1 ({(99, [0])} : Set Fact) := by
  intro f hf
  simp only [Set.mem_singleton_iff] at hf
  subst hf
  rfl

example : ¬ FactsOverSchema testSchema ({(99, [0])} : Set Fact) := by
  intro h
  have hmem := (h (99, [0]) rfl).1
  simp [testSchema, Erel] at hmem

example : SProgram.Safe (ofProgram []) ↔ Program.Safe ([] : Program) :=
  ofProgram_safe_iff []

example : ∀ r, SProgram.IsHead (ofProgram []) r ↔ Program.IsIDB ([] : Program) r :=
  fun r => isHead_ofProgram_iff [] r

/-- Empty-domain rule with trivial equality. -/
private def emptyEqRule : SRule :=
  ⟨Hrel, [], [Lit.pos Erel [], Lit.eq (Term.var 0) (Term.var 0)]⟩

private def emptyEqProg : SProgram := [emptyEqRule]

private def emptyInput : Finset Fact := {(Erel, [])}

/-- Empty-domain rule without equality. -/
private def emptyPlainRule : SRule :=
  ⟨Hrel, [], [Lit.pos Erel []]⟩

private def emptyPlainProg : SProgram := [emptyPlainRule]

private def plainGround : Cslib.LogicProgramming.GroundRule Fact :=
  ⟨(Hrel, []), {(Erel, [])}, ∅⟩

example : domain emptyEqProg emptyInput = ∅ := by decide
example : domain emptyPlainProg emptyInput = ∅ := by decide

example : emptyEqRule.localAssigns ∅ = [] :=
  emptyEqRule.localAssigns_empty_vars_ne_nil (by decide)

example : (emptyPlainRule.localAssigns ∅).length = 1 :=
  emptyPlainRule.localAssigns_empty_vars_nil (by decide)

example : emptyEqProg.ground (domain emptyEqProg emptyInput) = ∅ := by
  have hD : domain emptyEqProg emptyInput = ∅ := by decide
  rw [hD]
  have hL : emptyEqRule.localAssigns ∅ = [] :=
    emptyEqRule.localAssigns_empty_vars_ne_nil (by decide)
  simp [SProgram.ground, emptyEqProg, hL]

example : plainGround ∈ emptyPlainProg.ground (domain emptyPlainProg emptyInput) := by
  have hD : domain emptyPlainProg emptyInput = ∅ := by decide
  rw [hD, mem_ground]
  refine ⟨emptyPlainRule, by simp [emptyPlainProg], fun _ => 0, ?_, ?_, ?_⟩
  · intro v hv
    simp [emptyPlainRule, SRule.vars, varsOfTerms, Lit.vars] at hv
  · intro l hl
    simp [emptyPlainRule] at hl
    subst hl
    rfl
  · simp [SRule.groundAt, SRule.headFact, SRule.posFacts, SRule.negFacts,
      emptyPlainRule, plainGround]

/-- Equality-filtering rule. -/
private def eqRule : SRule :=
  ⟨Hrel, [Term.var 0],
    [Lit.pos Erel [Term.var 0], Lit.eq (Term.var 0) (Term.const 5)]⟩

private def eqProg : SProgram := [eqRule]

private def eqInput : Finset Fact := {(Erel, [5]), (Erel, [7])}

private def eqDom : Finset ℕ := domain eqProg eqInput

private def eqGround5 : Cslib.LogicProgramming.GroundRule Fact :=
  ⟨(Hrel, [5]), {(Erel, [5])}, ∅⟩

example : (5 : ℕ) ∈ eqDom := by
  unfold eqDom
  rw [mem_domain]
  exact Or.inl ⟨(Erel, [5]), by simp [eqInput], by simp⟩

example : eqGround5 ∈ eqProg.ground eqDom := by
  rw [mem_ground]
  have h5 : (∀ v ∈ eqRule.vars,
      ((fun _ => 5) : Cslib.Databases.ConjunctiveQueries.Assign) v ∈ eqDom) := by
    intro v _
    unfold eqDom
    rw [mem_domain]
    exact Or.inl ⟨(Erel, [5]), by simp [eqInput], by simp⟩
  obtain ⟨a, ha, hagree⟩ := exists_localAssigns_agree eqRule eqDom _ h5
  refine ⟨eqRule, by simp [eqProg], a, ?_, ?_, ?_⟩
  · intro v hv
    rw [hagree v hv]
    exact h5 v hv
  · have hbase : eqRule.eqHolds
        ((fun _ => 5) : Cslib.Databases.ConjunctiveQueries.Assign) := by
      intro l hl
      simp [eqRule] at hl
      cases hl with
      | inl h => subst h; rfl
      | inr h => subst h; rfl
    exact (eqRule.eqHolds_congr a _ (fun v hv => hagree v hv)).mpr hbase
  · have hcongr := eqRule.groundAt_congr a ((fun _ => 5) :
        Cslib.Databases.ConjunctiveQueries.Assign)
      (fun v hv => hagree v hv)
    rw [hcongr]
    simp [SRule.groundAt, SRule.headFact, SRule.posFacts, SRule.negFacts,
      Term.eval, eqRule, eqGround5]

example : ¬ ∃ g ∈ eqProg.ground eqDom, g.head = (Hrel, [7]) := by
  rintro ⟨g, hg, hhead⟩
  rw [mem_ground] at hg
  obtain ⟨R, hR, σ, _, heq, hgEq⟩ := hg
  simp [eqProg] at hR
  subst hR
  have hheadF : eqRule.headFact σ = (Hrel, [7]) := by
    rw [← hgEq] at hhead
    simpa [SRule.groundAt] using hhead
  have hσ7 : σ 0 = 7 := by
    simp [SRule.headFact, Term.eval, eqRule] at hheadF
    exact hheadF
  have hlit : Lit.eq (Term.var 0) (Term.const 5) ∈ eqRule.body := by
    simp [eqRule]
  have hcheck := heq _ hlit
  simp [Lit.eqCheck, Term.eval] at hcheck
  have hσ5 : σ 0 = 5 := of_decide_eq_true hcheck
  omega

/-- Contradictory-constants rule. -/
private def contraRule : SRule :=
  ⟨Hrel, [Term.const 0],
    [Lit.pos Erel [Term.const 0], Lit.eq (Term.const 1) (Term.const 2)]⟩

private def contraProg : SProgram := [contraRule]

private def contraInput : Finset Fact := {(Erel, [0])}

example : contraProg.IsHead Hrel := by decide
example : Hrel ∈ contraProg.heads := by decide
example : contraProg.ground (domain contraProg contraInput) = ∅ := by
  ext g
  simp only [Finset.notMem_empty, iff_false]
  intro hg
  rw [mem_ground] at hg
  obtain ⟨R, hR, σ, _, heq, _⟩ := hg
  simp [contraProg] at hR
  subst hR
  have hlit : Lit.eq (Term.const 1) (Term.const 2) ∈ contraRule.body := by
    simp [contraRule]
  have hcheck := heq _ hlit
  simp [Lit.eqCheck, Term.eval] at hcheck

/-- Repeated-variable rule. -/
private def repRule : SRule :=
  ⟨Hrel, [Term.var 0], [Lit.pos Erel [Term.var 0, Term.var 0]]⟩

private def repProg : SProgram := [repRule]

private def repInput : Finset Fact := {(Erel, [5, 5]), (Erel, [5, 6])}

example : ∀ g ∈ repProg.ground (domain repProg repInput),
    ∃ f ∈ g.pos, ∃ c, f = (Erel, [c, c]) := by
  intro g hg
  rw [mem_ground] at hg
  obtain ⟨R, hR, σ, _, _, hgEq⟩ := hg
  simp [repProg] at hR
  subst hR
  refine ⟨(Erel, [σ 0, σ 0]), ?_, σ 0, rfl⟩
  rw [← hgEq]
  simp [SRule.groundAt, SRule.posFacts, Term.eval, repRule]

example (g : Cslib.LogicProgramming.GroundRule Fact) :
    g ∈ eqProg.ground eqDom ↔ ∃ R ∈ eqProg,
      ∃ σ : Cslib.Databases.ConjunctiveQueries.Assign,
      (∀ v ∈ R.vars, σ v ∈ eqDom) ∧ R.eqHolds σ ∧ R.groundAt σ = g :=
  mem_ground eqProg eqDom g

example (σ : Cslib.Databases.ConjunctiveQueries.Assign)
    (hσ : ∀ v ∈ eqRule.vars, σ v ∈ eqDom) :
    ∃ a ∈ eqRule.localAssigns eqDom, ∀ v ∈ eqRule.vars, a v = σ v :=
  exists_localAssigns_agree eqRule eqDom σ hσ

example : (emptyPlainRule.localAssigns ∅).length = 1 :=
  SRule.localAssigns_empty_vars_nil emptyPlainRule (by decide)

example : emptyEqRule.localAssigns ∅ = [] :=
  SRule.localAssigns_empty_vars_ne_nil emptyEqRule (by decide)

example (c : ℕ) : c ∈ DList (domain eqProg eqInput) ↔ c ∈ domain eqProg eqInput :=
  mem_DList _ c

/-- Copy rule H(x) ← E(x). -/
private def copyRule : SRule :=
  ⟨Hrel, [Term.var 0], [Lit.pos Erel [Term.var 0]]⟩

private def copyProg : SProgram := [copyRule]

private def copyIJK : Finset Fact := {(Erel, [0])}

private lemma copyHeadMem : (Hrel, [0]) ∈ headPart copyProg copyIJK copyIJK copyIJK := by
  rw [mem_headPart]
  have hD0 : (0 : ℕ) ∈ domain copyProg copyIJK := by
    rw [mem_domain]
    exact Or.inl ⟨(Erel, [0]), by simp [copyIJK], by simp⟩
  refine ⟨copyRule, by simp [copyProg], (fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa using hD0
  · intro l hl
    simp [copyRule] at hl
    subst hl
    rfl
  · have hpos : copyRule.posFacts (fun _ => 0) = {(Erel, [0])} := by
      simp [SRule.posFacts, copyRule, Term.eval]
    intro g hg
    rw [hpos] at hg
    simp at hg
    subst hg
    simp [copyIJK]
  · have hneg : copyRule.negFacts (fun _ => 0) = ∅ := by
      simp [SRule.negFacts, copyRule]
    rw [hneg]
    simp
  · simp [SRule.headFact, copyRule, Term.eval]

example : (Hrel, [0]) ∈ gamma copyProg copyIJK copyIJK copyIJK := by
  rw [mem_gamma]
  exact Or.inr copyHeadMem

example : (Erel, [0]) ∈ carry copyProg copyIJK := by
  rw [mem_carry]
  exact ⟨by simp [copyIJK], by decide⟩

example : (Erel, [0]) ∈ gamma copyProg copyIJK copyIJK copyIJK := by
  rw [mem_gamma]
  exact Or.inl ⟨by simp [copyIJK], by decide⟩

example : (Erel, [0]) ∉ headPart copyProg copyIJK copyIJK copyIJK := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, _, _, _, _, hhead⟩
  simp [copyProg] at hR
  subst hR
  simp [SRule.headFact, copyRule] at hhead
  have hfst : Hrel = Erel := hhead.1
  simp [Hrel, Erel] at hfst

/-- Failing-equality rule H(0) ← E(0), 1 = 2. -/
private def failRule : SRule :=
  ⟨Hrel, [Term.const 0],
    [Lit.pos Erel [Term.const 0], Lit.eq (Term.const 1) (Term.const 2)]⟩

private def failProg : SProgram := [failRule]

private def failJ : Finset Fact := {(Hrel, [0]), (Erel, [0])}

example : (Hrel, [0]) ∉ carry failProg failJ := by
  rw [mem_carry]
  rintro ⟨_, hn⟩
  exact hn (by decide)

example : (Hrel, [0]) ∉ headPart failProg failJ failJ failJ := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, _, heq, _, _, _⟩
  simp [failProg] at hR
  subst hR
  have hlit : Lit.eq (Term.const 1) (Term.const 2) ∈ failRule.body := by
    simp [failRule]
  have hcheck := heq _ hlit
  simp [Lit.eqCheck, Term.eval] at hcheck

example : (Erel, [0]) ∈ carry failProg failJ := by
  rw [mem_carry]
  exact ⟨by simp [failJ], by decide⟩

example : (Erel, [0]) ∈ gamma failProg failJ failJ failJ := by
  rw [mem_gamma]
  exact Or.inl ⟨by simp [failJ], by decide⟩

example : gamma copyProg copyIJK copyIJK copyIJK ⊆
    gamma copyProg copyIJK {(Erel, [0]), (Erel, [1])} copyIJK := by
  apply gamma_mono_left
  simp [copyIJK]

private abbrev Prel : ℕ := 4
private abbrev Qrel : ℕ := 5

/-- Negative-body rule P(x) ← E(x), not Q(x). -/
private def negRule : SRule :=
  ⟨Prel, [Term.var 0],
    [Lit.pos Erel [Term.var 0], Lit.neg Qrel [Term.var 0]]⟩

private def negProg : SProgram := [negRule]

private def negJ : Finset Fact := {(Erel, [0])}

example : (Prel, [0]) ∈ headPart negProg negJ negJ ∅ := by
  rw [mem_headPart]
  have hD0 : (0 : ℕ) ∈ domain negProg negJ := by
    rw [mem_domain]
    exact Or.inl ⟨(Erel, [0]), by simp [negJ], by simp⟩
  refine ⟨negRule, by simp [negProg], (fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa using hD0
  · intro l hl
    simp [negRule] at hl
    cases hl with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  · have hpos : negRule.posFacts (fun _ => 0) = {(Erel, [0])} := by
      simp [SRule.posFacts, negRule, Term.eval]
    intro g hg
    rw [hpos] at hg
    simp at hg
    subst hg
    simp [negJ]
  · have hneg : negRule.negFacts (fun _ => 0) = {(Qrel, [0])} := by
      simp [SRule.negFacts, negRule, Term.eval]
    rw [hneg]
    simp
  · simp [SRule.headFact, negRule, Term.eval]

example : (Prel, [0]) ∉ headPart negProg negJ negJ {(Qrel, [0])} := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, _, _, _, hneg, hhead⟩
  simp [negProg] at hR
  subst hR
  have hQmem : (Qrel, [σ 0]) ∈ negRule.negFacts σ := by
    simp [SRule.negFacts, negRule, Term.eval]
  have hmemK : (Qrel, [σ 0]) ∈ ({(Qrel, [0])} : Finset Fact) := by
    have h2 : [σ 0] = [(0 : ℕ)] := by
      have hc := congrArg Prod.snd hhead
      simpa [SRule.headFact, negRule, Term.eval] using hc
    simp [h2]
  exact hneg _ hQmem hmemK

example : gamma negProg negJ negJ {(Qrel, [0])} ⊆ gamma negProg negJ negJ ∅ :=
  gamma_anti_right negProg negJ negJ (Finset.empty_subset _)

example : copyIJK ∪ gamma copyProg copyIJK copyIJK copyIJK =
    copyIJK ∪ headPart copyProg copyIJK copyIJK copyIJK :=
  union_gamma_self copyProg copyIJK copyIJK

/-- Positive copy rule H(x) ← E(x) as a positive-library rule. -/
private def posRule : Rule :=
  { rel := Hrel, query := { head := [Term.var 0], body := [(Erel, [Term.var 0])] } }

private def posProg : Program := [posRule]

private theorem pos_embed_eq : ofProgram posProg = copyProg := rfl

private theorem pos_signed_safe : (ofProgram posProg).Safe := by
  rw [pos_embed_eq]
  decide

private theorem pos_safe : posProg.Safe :=
  (ofProgram_safe_iff posProg).mp pos_signed_safe

private theorem pos_hJ :
    ∀ f ∈ copyIJK, ∀ c ∈ f.2, c ∈ domain (ofProgram posProg) copyIJK := by
  intro f hf c hc
  simp [copyIJK] at hf
  subst hf
  simp at hc
  subst hc
  rw [pos_embed_eq]
  rw [mem_domain]
  exact Or.inl ⟨(Erel, [0]), by simp [copyIJK], by simp⟩

example : (Hrel, [0]) ∈ posProg.conseq ↑copyIJK := by
  have hh := headPart_ofProgram posProg pos_safe copyIJK copyIJK copyIJK pos_hJ
  have hmem : (Hrel, [0]) ∈ headPart (ofProgram posProg) copyIJK copyIJK copyIJK := by
    rw [pos_embed_eq]
    exact copyHeadMem
  have hset : (Hrel, [0]) ∈ (↑(headPart (ofProgram posProg) copyIJK copyIJK copyIJK) : Set Fact) :=
    Finset.mem_coe.mpr hmem
  rw [hh] at hset
  exact hset

example : (Hrel, [0]) ∈ posProg.T ↑copyIJK := by
  have hg := gamma_ofProgram posProg pos_safe copyIJK copyIJK copyIJK pos_hJ
  have hmem : (Hrel, [0]) ∈ gamma (ofProgram posProg) copyIJK copyIJK copyIJK := by
    rw [pos_embed_eq, mem_gamma]
    exact Or.inr copyHeadMem
  have hset : (Hrel, [0]) ∈ (↑(gamma (ofProgram posProg) copyIJK copyIJK copyIJK) : Set Fact) :=
    Finset.mem_coe.mpr hmem
  rw [hg] at hset
  exact hset

example : (Erel, [0]) ∈ posProg.T ↑copyIJK := by
  have hg := gamma_ofProgram posProg pos_safe copyIJK copyIJK copyIJK pos_hJ
  have hmem : (Erel, [0]) ∈ gamma (ofProgram posProg) copyIJK copyIJK copyIJK := by
    rw [pos_embed_eq, mem_gamma]
    exact Or.inl ⟨by simp [copyIJK], by decide⟩
  have hset : (Erel, [0]) ∈ (↑(gamma (ofProgram posProg) copyIJK copyIJK copyIJK) : Set Fact) :=
    Finset.mem_coe.mpr hmem
  rw [hg] at hset
  exact hset

example : (Erel, [0]) ∉ posProg.conseq ↑copyIJK := by
  intro hcon
  have hh := headPart_ofProgram posProg pos_safe copyIJK copyIJK copyIJK pos_hJ
  have hset : (Erel, [0]) ∈ (↑(headPart (ofProgram posProg) copyIJK copyIJK copyIJK) : Set Fact) := by
    rw [hh]
    exact hcon
  have hfin : (Erel, [0]) ∈ headPart (ofProgram posProg) copyIJK copyIJK copyIJK :=
    Finset.mem_coe.mp hset
  rw [pos_embed_eq, mem_headPart] at hfin
  obtain ⟨R, hR, σ, _, _, _, _, hhead⟩ := hfin
  simp [copyProg] at hR
  subst hR
  simp [SRule.headFact, copyRule] at hhead
  have hfst : Hrel = Erel := hhead.1
  simp [Hrel, Erel] at hfst

private theorem eqProgFree : eqProg.NegFree := by decide
private theorem emptyEqFree : emptyEqProg.NegFree := by decide
private theorem emptyPlainFree : emptyPlainProg.NegFree := by decide
private theorem failProgFree : failProg.NegFree := by decide

private lemma eqHead5 :
    (Hrel, [5]) ∈ headPart eqProg eqInput eqInput eqInput := by
  rw [mem_headPart]
  have h5D : (5 : ℕ) ∈ domain eqProg eqInput := by
    rw [mem_domain]
    exact Or.inl ⟨(Erel, [5]), by simp [eqInput], by simp⟩
  refine ⟨eqRule, by simp [eqProg], (fun _ => 5), ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    exact h5D
  · intro l hl
    simp [eqRule] at hl
    cases hl with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  · have hp : eqRule.posFacts (fun _ => 5) = {(Erel, [5])} := by
      simp [SRule.posFacts, eqRule, Term.eval]
    intro g hg
    rw [hp] at hg
    simp at hg
    subst hg
    simp [eqInput]
  · have hn : eqRule.negFacts (fun _ => 5) = ∅ := by
      simp [SRule.negFacts, eqRule]
    rw [hn]
    simp
  · simp [SRule.headFact, eqRule, Term.eval]

private lemma eqHead7Not :
    (Hrel, [7]) ∉ headPart eqProg eqInput eqInput eqInput := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, _, heq, _, _, hhead⟩
  simp [eqProg] at hR
  subst hR
  have h7 : σ 0 = 7 := by
    have hc := congrArg Prod.snd hhead
    simpa [SRule.headFact, eqRule, Term.eval] using hc
  have hlit : Lit.eq (Term.var 0) (Term.const 5) ∈ eqRule.body := by
    simp [eqRule]
  have hc := heq _ hlit
  simp [Lit.eqCheck, Term.eval] at hc
  have h5 : σ 0 = 5 := of_decide_eq_true hc
  omega

example : (Hrel, [5]) ∈
    decode (Program.conseq (translate eqProg (domain eqProg eqInput))
      ↑(encode eqInput)) := by
  have hA := headPart_eq_decode_conseq eqProg eqProgFree eqInput eqInput eqInput
  have hc : (Hrel, [5]) ∈ (↑(headPart eqProg eqInput eqInput eqInput) : Set Fact) :=
    Finset.mem_coe.mpr eqHead5
  rw [hA] at hc
  exact hc

example : (Hrel, [7]) ∉
    decode (Program.conseq (translate eqProg (domain eqProg eqInput))
      ↑(encode eqInput)) := by
  intro hcon
  have hA := headPart_eq_decode_conseq eqProg eqProgFree eqInput eqInput eqInput
  rw [← hA] at hcon
  exact eqHead7Not (Finset.mem_coe.mp hcon)

private lemma emptyEqHeadNot :
    (Hrel, []) ∉ headPart emptyEqProg emptyInput emptyInput emptyInput := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, hD, _, _, _, _⟩
  simp [emptyEqProg] at hR
  subst hR
  have h0 : (0 : ℕ) ∈ emptyEqRule.vars := by decide
  have hm := hD 0 h0
  have hE : domain emptyEqProg emptyInput = ∅ := by decide
  rw [hE] at hm
  simp at hm

private lemma emptyPlainHead :
    (Hrel, []) ∈ headPart emptyPlainProg emptyInput emptyInput emptyInput := by
  rw [mem_headPart]
  refine ⟨emptyPlainRule, by simp [emptyPlainProg], (fun _ => 0), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro v hv
    simp [emptyPlainRule, SRule.vars, varsOfTerms, Lit.vars] at hv
  · intro l hl
    simp [emptyPlainRule] at hl
    subst hl
    rfl
  · have hp : emptyPlainRule.posFacts (fun _ => 0) = {(Erel, [])} := by
      simp [SRule.posFacts, emptyPlainRule]
    intro g hg
    rw [hp] at hg
    simp at hg
    subst hg
    simp [emptyInput]
  · have hn : emptyPlainRule.negFacts (fun _ => 0) = ∅ := by
      simp [SRule.negFacts, emptyPlainRule]
    rw [hn]
    simp
  · simp [SRule.headFact, emptyPlainRule]

example : (Hrel, []) ∉
    decode (Program.conseq (translate emptyEqProg (domain emptyEqProg emptyInput))
      ↑(encode emptyInput)) := by
  intro hcon
  have hA := headPart_eq_decode_conseq emptyEqProg emptyEqFree emptyInput
    emptyInput emptyInput
  rw [← hA] at hcon
  exact emptyEqHeadNot (Finset.mem_coe.mp hcon)

example : (Hrel, []) ∈
    decode (Program.conseq (translate emptyPlainProg
      (domain emptyPlainProg emptyInput)) ↑(encode emptyInput)) := by
  have hA := headPart_eq_decode_conseq emptyPlainProg emptyPlainFree emptyInput
    emptyInput emptyInput
  have hc : (Hrel, []) ∈
      (↑(headPart emptyPlainProg emptyInput emptyInput emptyInput) : Set Fact) :=
    Finset.mem_coe.mpr emptyPlainHead
  rw [hA] at hc
  exact hc

private lemma failGammaNot :
    (Hrel, [0]) ∉ gamma failProg failJ failJ failJ := by
  rw [mem_gamma]
  rintro (⟨hj, hn⟩ | hh)
  · exact hn (by decide)
  · rw [mem_headPart] at hh
    obtain ⟨R, hR, σ, _, heq, _, _, _⟩ := hh
    simp [failProg] at hR
    subst hR
    have hlit : Lit.eq (Term.const 1) (Term.const 2) ∈ failRule.body := by
      simp [failRule]
    have hc := heq _ hlit
    simp [Lit.eqCheck, Term.eval] at hc

private lemma failGammaE : (Erel, [0]) ∈ gamma failProg failJ failJ failJ := by
  rw [mem_gamma]
  exact Or.inl ⟨by simp [failJ], by decide⟩

example : (Hrel, [0]) ∉
    decode ((Program.T (translate failProg (domain failProg failJ)))
      ↑(encode failJ)) := by
  intro hcon
  have hA := gamma_eq_decode_T failProg failProgFree failJ failJ failJ
  rw [← hA] at hcon
  exact failGammaNot (Finset.mem_coe.mp hcon)

example : (Erel, [0]) ∈
    decode ((Program.T (translate failProg (domain failProg failJ)))
      ↑(encode failJ)) := by
  have hA := gamma_eq_decode_T failProg failProgFree failJ failJ failJ
  have hc : (Erel, [0]) ∈ (↑(gamma failProg failJ failJ failJ) : Set Fact) :=
    Finset.mem_coe.mpr failGammaE
  rw [hA] at hc
  exact hc

/-- `carry` keeps raw non-head facts; EDB reading needs schema inputs. -/
private def rawFact : Fact := (6, [0])
private def rawJ : Finset Fact := copyIJK ∪ {rawFact}
private def ehSchema : Schema := ⟨{Erel, Hrel}, ar1⟩
example : rawFact ∈ carry copyProg rawJ ∧ ¬ FactsOverSchema ehSchema {rawFact} := by
  constructor
  · rw [mem_carry]
    exact ⟨by simp [rawJ, rawFact, copyIJK], by decide⟩
  · intro h
    have hmem := (h rawFact rfl).1
    simp [ehSchema, rawFact, Hrel, Erel] at hmem

private def repJdiag : Finset Fact := {(Erel, [5, 5])}
private def repJoff : Finset Fact := {(Erel, [5, 6])}

example : (Hrel, [5]) ∈ headPart repProg repInput repJdiag repJdiag := by
  rw [mem_headPart]
  have hD5 : (5 : ℕ) ∈ domain repProg repInput := by
    rw [mem_domain]
    exact Or.inl ⟨(Erel, [5, 5]), by simp [repInput], by simp⟩
  refine ⟨repRule, by simp [repProg], (fun _ => 5), ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    exact hD5
  · intro l hl
    simp [repRule] at hl
    subst hl
    rfl
  · have hp : repRule.posFacts (fun _ => 5) = {(Erel, [5, 5])} := by
      simp [SRule.posFacts, repRule, Term.eval]
    intro g hg
    rw [hp] at hg
    simp at hg
    subst hg
    simp [repJdiag]
  · have hn : repRule.negFacts (fun _ => 5) = ∅ := by
      simp [SRule.negFacts, repRule]
    rw [hn]
    simp
  · simp [SRule.headFact, repRule, Term.eval]

example : (Hrel, [5]) ∉ headPart repProg repInput repJoff repJoff := by
  rw [mem_headPart]
  rintro ⟨R, hR, σ, _, _, hpos, _, hhead⟩
  simp [repProg] at hR
  subst hR
  have hmem : (Erel, [σ 0, σ 0]) ∈ repRule.posFacts σ := by
    simp [SRule.posFacts, repRule, Term.eval]
  have hJ := hpos _ hmem
  have h5 : σ 0 = 5 := by
    have hc := congrArg Prod.snd hhead
    simpa [SRule.headFact, repRule, Term.eval] using hc
  simp [repJoff, h5] at hJ

private def emptyExtI : Finset Fact := emptyInput ∪ {(7, [0])}

example : (Hrel, []) ∈ headPart emptyEqProg emptyExtI emptyInput emptyInput := by
  rw [mem_headPart]
  have hD0 : (0 : ℕ) ∈ domain emptyEqProg emptyExtI := by
    rw [mem_domain]
    exact Or.inl ⟨(7, [0]), by simp [emptyExtI], by simp⟩
  refine ⟨emptyEqRule, by simp [emptyEqProg], (fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    simpa using hD0
  · intro l hl
    simp [emptyEqRule] at hl
    cases hl with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  · have hp : emptyEqRule.posFacts (fun _ => 0) = {(Erel, [])} := by
      simp [SRule.posFacts, emptyEqRule]
    intro g hg
    rw [hp] at hg
    simp at hg
    subst hg
    simp [emptyInput]
  · have hn : emptyEqRule.negFacts (fun _ => 0) = ∅ := by
      simp [SRule.negFacts, emptyEqRule]
    rw [hn]
    simp
  · simp [SRule.headFact, emptyEqRule]

end Cslib.Databases.Datalog.NegationTests
