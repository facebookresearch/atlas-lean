/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EDOLGrammarNonEmptinessDefs

namespace MetaMathlibExt.Complexity.NPComplete.EDOLGrammarNonEmptiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : EDOLGrammarNonEmptinessInstance) :
    edolGrammarNonEmptinessDec (bitEncode i) = true ↔ WellFormed i ∧ EDOLGrammarNonEmptinessFeasible i := by
  simp [edolGrammarNonEmptinessDec, bitDecode_bitEncode]

/-- The start nonterminal `S`. -/
private abbrev S0 : LSymbol := (false, 0)

/-- The terminal `a`. -/
private abbrev a0 : LSymbol := (true, 0)

/-- The table `S → a`, `a → a`. -/
private abbrev tYes : EDOLGrammarNonEmptiness.Table := [(S0, [a0]), (a0, [a0])]

/-- A table with exactly one production for each of `S` and `a` satisfies the EDOL condition. -/
private theorem edol_unique (wS wa : List LSymbol) (x : LSymbol)
    (hx : EDOLGrammarNonEmptiness.IsSymbol 1 1 x) :
    ∃! w, (x, w) ∈ ([(S0, wS), (a0, wa)] : EDOLGrammarNonEmptiness.Table) := by
  obtain ⟨b, v⟩ := x
  have hv : v = 0 := by cases b <;> simp [EDOLGrammarNonEmptiness.IsSymbol] at hx <;> omega
  subst hv
  cases b
  · exact ⟨wS, by simp, fun w hw => by simpa using hw⟩
  · exact ⟨wa, by simp, fun w hw => by simpa using hw⟩

/-- A grammar with the one table `S → wS`, `a → wa` over `S` and `a` is well formed. -/
private theorem wellFormed_one (wS wa : List LSymbol) (hS : ∀ y ∈ wS, y = S0 ∨ y = a0)
    (ha : ∀ y ∈ wa, y = S0 ∨ y = a0) : WellFormed (1, 1, [[(S0, wS), (a0, wa)]], 0) := by
  refine ⟨by decide, fun t ht p hp => ?_, rfl, fun t ht x hx => ?_⟩
  · simp only [List.mem_singleton] at ht
    subst ht
    have sym : ∀ y, y = S0 ∨ y = a0 → EDOLGrammarNonEmptiness.IsSymbol 1 1 y := by
      rintro y (rfl | rfl) <;> simp [EDOLGrammarNonEmptiness.IsSymbol]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨sym _ (Or.inl rfl), fun y hy => sym y (hS y hy)⟩
    · exact ⟨sym _ (Or.inr rfl), fun y hy => sym y (ha y hy)⟩
  · simp only [List.mem_singleton] at ht
    subst ht
    exact edol_unique wS wa x hx

/-- A step of the table `S → wS`, `a → wa` from a one-symbol string. -/
private theorem step_single {wS wa v : List LSymbol} {x : LSymbol}
    (h : EDOLGrammarNonEmptiness.TableStep [(S0, wS), (a0, wa)] [x] v) :
    (x = S0 ∧ v = wS) ∨ (x = a0 ∧ v = wa) := by
  obtain ⟨ws, hws, rfl⟩ := h
  obtain ⟨w, ws', hw, hrest, rfl⟩ := List.forall₂_cons_left_iff.1 hws
  rw [List.forall₂_nil_left_iff] at hrest
  subst hrest
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The table `S → S`, `a → a`, which never leaves `S`. -/
private abbrev tLoop : Table := [(S0, [S0]), (a0, [a0])]

/-- The grammar `S → a` derives the terminal string `a`. -/
private theorem yes_feasible : EDOLGrammarNonEmptinessFeasible (1, 1, [tYes], 0) :=
  ⟨[a0], by simp, Relation.ReflTransGen.single ⟨tYes, by simp, [[a0]], by simp, rfl⟩⟩

/-- With `S → S` every derivable string is `S`, so no terminal string is derivable. -/
private theorem loop_not_feasible : ¬ EDOLGrammarNonEmptinessFeasible (1, 1, [tLoop], 0) := by
  rintro ⟨v, hv, hder⟩
  have : v = [S0] := by
    clear hv
    induction hder with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨t, ht, hts⟩ := hstep
      simp only [List.mem_singleton] at ht
      subst ht
      rcases step_single hts with ⟨-, rfl⟩ | ⟨h, -⟩
      · rfl
      · simp at h
  subst this
  simp at hv

/-- The decision problem accepts the grammar `S → a`. -/
example : edolGrammarNonEmptinessDec (bitEncode ((1, 1, [tYes], 0) :
    EDOLGrammarNonEmptinessInstance)) = true :=
  (dec_bitEncode _).2 ⟨wellFormed_one _ _ (by simp) (by simp), yes_feasible⟩

/-- It rejects the grammar `S → S`, a well-formed EDOL grammar with an empty language. -/
example : WellFormed (1, 1, [tLoop], 0) ∧ edolGrammarNonEmptinessDec
    (bitEncode ((1, 1, [tLoop], 0) : EDOLGrammarNonEmptinessInstance)) = false :=
  ⟨wellFormed_one _ _ (by simp) (by simp), by
    simp [edolGrammarNonEmptinessDec, bitDecode_bitEncode, loop_not_feasible]⟩

/-- It rejects two copies of the table `S → a`: the language is still nonempty, and only the
one-table requirement of an EDOL grammar rejects it. -/
example : EDOLGrammarNonEmptinessFeasible (1, 1, [tYes, tYes], 0) ∧ edolGrammarNonEmptinessDec
    (bitEncode ((1, 1, [tYes, tYes], 0) : EDOLGrammarNonEmptinessInstance)) = false := by
  have hw : ¬ WellFormed (1, 1, [tYes, tYes], 0) := fun h => absurd h.2.2.1 (by decide)
  exact ⟨⟨[a0], by simp, Relation.ReflTransGen.single ⟨tYes, by simp, [[a0]], by simp, rfl⟩⟩,
    by simp [edolGrammarNonEmptinessDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the start nonterminal `1` is out of range. -/
example : ¬ WellFormed (1, 1, [tYes], 1) := fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : edolGrammarNonEmptinessDec [true] = false := by
  have h : bitDecode (α := EDOLGrammarNonEmptinessInstance) [true] = none := rfl
  simp [edolGrammarNonEmptinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.EDOLGrammarNonEmptiness
