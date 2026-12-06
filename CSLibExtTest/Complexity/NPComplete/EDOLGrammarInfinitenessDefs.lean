/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EDOLGrammarInfinitenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.EDOLGrammarInfiniteness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EDOLGrammarNonEmptiness (EDOLGrammarNonEmptinessInstance LSymbol Step WellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : EDOLGrammarNonEmptinessInstance) :
    edolGrammarInfinitenessDec (bitEncode i) = true ↔ WellFormed i ∧ EDOLGrammarInfinitenessFeasible i := by
  simp [edolGrammarInfinitenessDec, bitDecode_bitEncode]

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

/-- The table `S → a`, `a → aa`, which doubles the string every step. -/
private abbrev tDouble : EDOLGrammarNonEmptiness.Table := [(S0, [a0]), (a0, [a0, a0])]

/-- One step of `tDouble` doubles a string of `a`s. -/
private theorem double_step (ts : List EDOLGrammarNonEmptiness.Table) (ht : tDouble ∈ ts)
    (m : ℕ) : Step ts (List.replicate m a0) (List.replicate (2 * m) a0) := by
  refine ⟨tDouble, ht, List.replicate m [a0, a0], ?_, ?_⟩
  · induction m with
    | zero => exact List.Forall₂.nil
    | succ m ih => exact List.Forall₂.cons (by simp) ih
  · induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, show 2 * (m + 1) = 2 * m + 2 by omega]
      simp [List.replicate_succ]

/-- With `tDouble` the string of `2ⁿ` letters `a` is derivable for every `n`. -/
private theorem double_derives (ts : List EDOLGrammarNonEmptiness.Table) (ht : tDouble ∈ ts)
    (n : ℕ) : Relation.ReflTransGen (Step ts) [S0] (List.replicate (2 ^ n) a0) := by
  induction n with
  | zero => exact Relation.ReflTransGen.single ⟨tDouble, ht, [[a0]], by simp, rfl⟩
  | succ n ih => exact ih.tail (by rw [pow_succ, mul_comm]; exact double_step ts ht _)

/-- With `tDouble` the language contains `a^(2ⁿ)` for every `n`, so it is infinite. -/
private theorem double_infinite (ts : List EDOLGrammarNonEmptiness.Table) (ht : tDouble ∈ ts) :
    EDOLGrammarInfinitenessFeasible (1, 1, ts, 0) := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => List.replicate (2 ^ n) a0)
    (fun m n h => Nat.pow_right_injective le_rfl ?_) fun n => ⟨by simp, double_derives ts ht n⟩
  simpa using congrArg List.length h

/-- With `S → a`, `a → a` every derivable string is `S` or `a`, so the language is `{a}`. -/
private theorem yes_finite : ¬ EDOLGrammarInfinitenessFeasible (1, 1, [tYes], 0) := by
  intro hinf
  apply hinf
  refine (Set.finite_singleton [a0]).subset fun v hmem => ?_
  obtain ⟨hv, hder⟩ := hmem
  have : v = [S0] ∨ v = [a0] := by
    clear hv
    induction hder with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨t, ht, hts⟩ := hstep
      simp only [List.mem_singleton] at ht
      subst ht
      rcases ih with rfl | rfl <;> rcases step_single hts with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  rcases this with rfl | rfl
  · simp at hv
  · rfl

/-- The decision problem accepts the doubling grammar `S → a`, `a → aa`. -/
example : edolGrammarInfinitenessDec (bitEncode ((1, 1, [tDouble], 0) :
    EDOLGrammarNonEmptinessInstance)) = true :=
  (dec_bitEncode _).2 ⟨wellFormed_one _ _ (by simp) (by simp), double_infinite _ (by simp)⟩

/-- It rejects the grammar `S → a`, `a → a`, a well-formed EDOL grammar with language `{a}`. -/
example : WellFormed (1, 1, [tYes], 0) ∧ edolGrammarInfinitenessDec
    (bitEncode ((1, 1, [tYes], 0) : EDOLGrammarNonEmptinessInstance)) = false :=
  ⟨wellFormed_one _ _ (by simp) (by simp), by
    simp [edolGrammarInfinitenessDec, bitDecode_bitEncode, yes_finite]⟩

/-- It rejects two copies of the doubling table: the language is still infinite, and only the
one-table requirement of an EDOL grammar rejects it. -/
example : EDOLGrammarInfinitenessFeasible (1, 1, [tDouble, tDouble], 0) ∧
    edolGrammarInfinitenessDec
      (bitEncode ((1, 1, [tDouble, tDouble], 0) : EDOLGrammarNonEmptinessInstance)) = false := by
  have hw : ¬ WellFormed (1, 1, [tDouble, tDouble], 0) := fun h => absurd h.2.2.1 (by decide)
  exact ⟨double_infinite _ (by simp), by
    simp [edolGrammarInfinitenessDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : edolGrammarInfinitenessDec [true] = false := by
  have h : bitDecode (α := EDOLGrammarNonEmptinessInstance) [true] = none := rfl
  simp [edolGrammarInfinitenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.EDOLGrammarInfiniteness
