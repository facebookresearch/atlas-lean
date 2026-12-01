/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PrefixVocabulary

/-! # Tests for prefix-vocabulary classes -/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

-- The outer blocks may each be empty, but the middle universal is compulsory.
example : PrefixBlock.Matches [.anyNumber .ex, .one .all, .anyNumber .ex] [.all] := by
  change ∃ (n : ℕ) (tail : List PrenexQuantifier),
    [.all] = List.replicate n .ex ++ tail ∧ PrefixBlock.Matches [.one .all, .anyNumber .ex] tail
  exact ⟨0, [.all], rfl, [], rfl, 0, [], rfl, rfl⟩

example : ¬ PrefixBlock.Matches [.one .all] [.ex] := by
  simp [PrefixBlock.Matches]

private def tiny : Language where
  Functions := fun _ => Bool
  Relations := fun _ => Bool

private def c0 : tiny.Term (Empty ⊕ Fin 0) := .func (l := 0) false Fin.elim0
private def equality : PrenexFormula tiny Empty 0 := .equal c0 c0

private def oneConstant : PrefixVocabularyClass where
  prefixBlocks := none
  relationBound := fun _ => ⊤
  functionBound := fun n => if n = 0 then 1 else 0
  allowsEquality := true

-- Two occurrences of a constant exhaust, but do not exceed, the arity-zero allowance.
example : oneConstant.Contains equality := by
  refine ⟨.matrix trivial, trivial, fun _ => rfl, fun _ => le_top, ?_⟩
  intro n
  have hsymbols : formulaSymbols equality.toBoundedFormula = {Sum.inl ⟨0, false⟩} := by
    simp [equality, c0, PrenexFormula.toBoundedFormula, formulaSymbols, termSymbols]
  change {f : Σ k, tiny.Functions k | Sum.inl f ∈ formulaSymbols equality.toBoundedFormula ∧
    f.1 = n}.encard ≤ if n = 0 then 1 else 0
  rw [hsymbols]
  by_cases h : n = 0
  · subst n
    change _ ≤ 1
    rw [← Set.encard_singleton (⟨0, false⟩ : Σ k, tiny.Functions k)]
    apply Set.encard_mono
    intro f hf
    exact Sum.inl.inj hf.1
  · have hEmpty : {f : Σ k, tiny.Functions k |
        Sum.inl f ∈ ({Sum.inl ⟨0, false⟩} : Set tiny.Symbols) ∧ f.1 = n} = ∅ := by
      ext f
      constructor
      · intro hf
        have hf' : f = ⟨0, false⟩ := Sum.inl.inj hf.1
        subst f
        exact (h hf.2.symm).elim
      · simp
    rw [hEmpty]
    simp [h]

private def noEquality : PrefixVocabularyClass := { oneConstant with allowsEquality := false }

example : ¬ noEquality.Contains equality := by
  intro h
  exact Bool.noConfusion (h.2.2.1 trivial)

-- Equality in the right branch of an implication under a universal binder still counts.
private def nestedEquality : PrenexFormula tiny Empty 0 :=
  .quant .all (.imp .bot (.equal (.var (.inr 0)) (.var (.inr 0))))

private def universalWithoutEquality : PrefixVocabularyClass where
  prefixBlocks := some [.one .all]
  relationBound := fun _ => 0
  functionBound := fun _ => 0
  allowsEquality := false

example :
    ({ universalWithoutEquality with allowsEquality := true }).Contains nestedEquality ∧
      ¬ universalWithoutEquality.Contains nestedEquality := by
  constructor
  · refine ⟨.quant (.matrix ⟨trivial, trivial⟩), ⟨[], rfl, rfl⟩, fun _ => rfl, ?_, ?_⟩
    all_goals
      intro n
      simp [nestedEquality, PrenexFormula.toBoundedFormula, formulaSymbols, termSymbols,
        universalWithoutEquality]
  · intro h
    exact Bool.noConfusion (h.2.2.1 (Or.inr trivial))

-- A binder hidden under a connective is not part of a prenex matrix.
example :
    ¬ noEquality.Contains
      (.imp (.quant .all .bot) .bot : PrenexFormula tiny Empty 0) := by
  intro h
  cases h.1 with
  | matrix hm => exact hm.1

private def prefixedUnary (r : Bool) : PrenexFormula tiny Empty 0 :=
  .quant .ex (.quant .all (.rel (k := 1) r (fun _ => .var (.inr 1))))

private def oneUnaryOnly : PrefixVocabularyClass where
  prefixBlocks := some [.anyNumber .ex, .one .all]
  relationBound := fun n => if n = 1 then 1 else 0
  functionBound := fun _ => 0
  allowsEquality := false

-- A full sentence in a nontrivial prefix class. Unused ambient symbols are not counted.
example : oneUnaryOnly.Contains (prefixedUnary false) := by
  refine ⟨.quant (.quant (.matrix trivial)), ?_, ?_, ?_, ?_⟩
  · exact ⟨1, [.all], rfl, [], rfl, rfl⟩
  · exact fun h => False.elim h
  · intro n
    have hf : formulaSymbols (prefixedUnary false).toBoundedFormula = {Sum.inr ⟨1, false⟩} := by
      simp [prefixedUnary, PrenexFormula.toBoundedFormula, BoundedFormula.ex, BoundedFormula.not,
        formulaSymbols, termSymbols]
    change {r : Σ k, tiny.Relations k | Sum.inr r ∈ formulaSymbols
      (prefixedUnary false).toBoundedFormula ∧ r.1 = n}.encard ≤ if n = 1 then 1 else 0
    rw [hf]
    by_cases hn : n = 1
    · subst n
      change _ ≤ 1
      rw [← Set.encard_singleton (⟨1, false⟩ : Σ k, tiny.Relations k)]
      exact Set.encard_mono (fun r hr => Sum.inr.inj hr.1)
    · have hEmpty : {r : Σ k, tiny.Relations k |
          Sum.inr r ∈ ({Sum.inr ⟨1, false⟩} : Set tiny.Symbols) ∧ r.1 = n} = ∅ := by
        ext r
        constructor
        · intro hr
          have hr' : r = ⟨1, false⟩ := Sum.inr.inj hr.1
          subst r
          exact (hn hr.2.symm).elim
        · simp
      rw [hEmpty]
      simp [hn]
  · intro n
    simp [prefixedUnary, PrenexFormula.toBoundedFormula, BoundedFormula.ex, BoundedFormula.not,
      formulaSymbols, termSymbols, oneUnaryOnly]

private def eitherUnary : PrenexFormula tiny Empty 0 :=
  .quant .all (.imp (.rel (k := 1) false (fun _ => .var (.inr 0)))
    (.rel (k := 1) true (fun _ => .var (.inr 0))))

-- Distinct unary symbols, unlike repeated occurrences, exceed the allowance of one.
example : ¬ oneUnaryOnly.Contains eitherUnary := by
  intro h
  have hb := h.2.2.2.1 1
  have hsymbols : formulaSymbols eitherUnary.toBoundedFormula =
      {Sum.inr ⟨1, true⟩, Sum.inr ⟨1, false⟩} := by
    simp [eitherUnary, PrenexFormula.toBoundedFormula, formulaSymbols, termSymbols]
  change {r : Σ k, tiny.Relations k | Sum.inr r ∈ formulaSymbols eitherUnary.toBoundedFormula ∧
    r.1 = 1}.encard ≤ 1 at hb
  rw [hsymbols] at hb
  have hpair : {r : Σ k, tiny.Relations k |
      Sum.inr r ∈ ({Sum.inr ⟨1, true⟩, Sum.inr ⟨1, false⟩} : Set tiny.Symbols) ∧ r.1 = 1} =
      {⟨1, true⟩, ⟨1, false⟩} := by
    ext r
    simp [and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> rfl
  have hne : (⟨1, true⟩ : Σ k, tiny.Relations k) ≠ ⟨1, false⟩ := by
    intro hEq
    exact Bool.noConfusion (congrArg (fun r : Σ k, tiny.Relations k => (r.2 : Bool)) hEq)
  rw [hpair, Set.encard_pair hne] at hb
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hb

-- The promise problem uses the same fixed structural coding for every class.
example {C D : PrefixVocabularyClass}
    (hCD : ∀ φ : PrenexFormula prefixVocabularyLanguage Empty 0, C.Contains φ → D.Contains φ)
    (hD : D.HasDecidableSatisfiability) : C.HasDecidableSatisfiability := by
  obtain ⟨accepts, dec, correct⟩ := hD
  exact ⟨accepts, dec, fun φ hφ => correct φ (hCD φ hφ)⟩

private abbrev StandardSentence := PrenexFormula prefixVocabularyLanguage Empty 0

-- The codes require neither a caller-supplied encoder nor a free choice of language.
example : (PrenexFormula.bot : StandardSentence).prefixVocabularyCode ≠
    (PrenexFormula.neg .bot : StandardSentence).prefixVocabularyCode := by decide

example : (PrenexFormula.quant .all .bot : StandardSentence).prefixVocabularyCode ≠
    (PrenexFormula.quant .ex .bot : StandardSentence).prefixVocabularyCode := by decide

private def testConstant (i : ℕ) : prefixVocabularyLanguage.Term (Empty ⊕ Fin 0) :=
  .func (l := 0) i Fin.elim0

private def testAtom (r i : ℕ) : StandardSentence := .rel (k := 1) r fun _ => testConstant i

-- A predicate index is distinct from an operand's constant index.
example : (testAtom 3 0).prefixVocabularyCode ≠ (testAtom 0 3).prefixVocabularyCode := by decide

example : (testAtom 3 0).prefixVocabularyCode ≠ (testAtom 3 1).prefixVocabularyCode := by decide
