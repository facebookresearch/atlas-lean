/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearTimeContextSensitiveLanguageMembershipDefs

namespace MetaMathlibExt.Complexity.NPComplete.LinearTimeContextSensitiveLanguageMembership

open Cslib.Language
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The membership problem of a grammar accepts an encoding exactly when the word is in its
language. -/
example {N : Type} (g : CSGrammar ℕ N) (w : List ℕ) :
    membershipDec g (bitEncode w) = true ↔ w ∈ language g := by
  simp [membershipDec, bitDecode_bitEncode]

/-- The grammar with one nonterminal and the single production `S → 0`. -/
private def g0 : CSGrammar ℕ Unit where
  rules := [([Symbol.nonterminal ()], [Symbol.terminal 0])]
  initial := ()

/-- `g0` is context-sensitive. -/
example : IsContextSensitive g0 := by
  show ∀ r ∈ g0.rules, r.1.any (·.isNonterminal) = true ∧ r.1.length ≤ r.2.length
  decide

/-- An erasing production `S → ε` is not context-sensitive. -/
example : ¬ IsContextSensitive ({ rules := [([Symbol.nonterminal ()], [])], initial := () } :
    CSGrammar ℕ Unit) := by
  intro h
  exact absurd (h _ (List.mem_singleton_self _)).2 (by decide)

/-- One step of `g0`: `S` rewrites to `0`. -/
private theorem g0_step : Rewrites g0 [Symbol.nonterminal ()] [Symbol.terminal 0] := by
  have h := Cslib.Decidability.Rewriting.Step.mk (R := g0.rules) [] [] (List.mem_singleton_self _)
  unfold Rewrites
  simpa using h

/-- The only sentential forms of `g0` are `S` and `0`. -/
private theorem g0_reach {w : List (Symbol ℕ Unit)} (h : Derives g0 [Symbol.nonterminal ()] w) :
    w = [Symbol.nonterminal ()] ∨ w = [Symbol.terminal 0] := by
  unfold Derives Cslib.Decidability.Rewriting.Derives at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨u, v, hr⟩ := hs
    simp only [g0, List.mem_singleton, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases ih with h | h
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      exact Or.inr rfl
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      simp at h

/-- The language of `g0` is `{[0]}`. -/
private theorem mem_g0 (w : List ℕ) : w ∈ language g0 ↔ w = [0] := by
  constructor
  · intro h
    rcases g0_reach h with h | h
    · cases w <;> simp at h
    · cases w with
      | nil => simp at h
      | cons a t => cases t <;> simp_all
  · rintro rfl
    exact Relation.ReflTransGen.single g0_step

/-- The membership problem of `g0` accepts the encoding of `[0]`. -/
example : membershipDec g0 (bitEncode [0]) = true := by
  simp [membershipDec, bitDecode_bitEncode, mem_g0]

/-- It rejects the encoding of the empty word. -/
example : membershipDec g0 (bitEncode ([] : List ℕ)) = false := by
  simp [membershipDec, bitDecode_bitEncode, mem_g0]

/-- It rejects the encoding of `[1]`. -/
example : membershipDec g0 (bitEncode [1]) = false := by
  simp [membershipDec, bitDecode_bitEncode, mem_g0]

/-- `[0]` has a derivation of one step, and none of zero steps. -/
example : DerivableWithin g0 1 [0] ∧ ¬ DerivableWithin g0 0 [0] := by
  refine ⟨⟨[[Symbol.terminal 0]], by decide, ?_, rfl⟩, ?_⟩
  · exact List.IsChain.cons_cons g0_step (List.isChain_singleton _)
  · rintro ⟨l, hl, -, hlast⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hlast
    simp at hlast

/-- `g0` is linear time, with constant `1`. -/
example : IsLinearTime g0 := by
  refine ⟨1, fun w hw => ?_⟩
  rw [(mem_g0 w).mp hw]
  exact ⟨[[Symbol.terminal 0]], by decide,
    List.IsChain.cons_cons g0_step (List.isChain_singleton _), rfl⟩

/-- A lone continuation bit is a truncated word encoding. -/
example : membershipDec g0 [true] = false := by
  have h : bitDecode (α := List ℕ) [true] = none := rfl
  simp [membershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.LinearTimeContextSensitiveLanguageMembership
