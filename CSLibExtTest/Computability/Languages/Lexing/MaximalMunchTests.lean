/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Lexing.MaximalMunch

/-! # Maximal-munch lexing regression tests -/

namespace Cslib.Language.Lexing

open RegularExpression (char)

private def rules : List (RegularExpression Char × Nat) :=
  [(1, 0), (char 'a', 1), (char 'a' * char 'b', 2), (char 'a' * char 'b', 3),
    (char 'b', 4), (char 'b', 1)]

-- On `aba`, the matching prefixes at the start are ε, `a`, and `ab`.
-- `ab` wins over `a`, the first `ab` rule wins the tie, and the tail is `a`.
private theorem aba_tokenizes :
    IsMaximalMunchTokenization rules ['a', 'b', 'a'] [(['a', 'b'], 2), (['a'], 1)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff, List.drop, List.length_cons, List.length_nil]
  decide

-- The shorter split would consume the whole input, but it violates maximal munch.
example : ¬ IsMaximalMunchTokenization rules ['a', 'b', 'a']
    [(['a'], 1), (['b'], 4), (['a'], 1)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff, List.drop, List.length_cons, List.length_nil]
  decide

-- The later rule matching the same maximal prefix cannot supply the label.
example : ¬ IsMaximalMunchToken rules ['a', 'b'] ['a', 'b'] 3 := by
  rw [isMaximalMunchToken_iff]
  decide

-- The earlier `a` with label 1 does not raise the priority of the later `b` with label 1.
example : IsMaximalMunchToken rules ['b'] ['b'] 4 ∧ ¬ IsMaximalMunchToken rules ['b'] ['b'] 1 := by
  simp only [isMaximalMunchToken_iff]
  decide

-- `b` matches a rule but is not a prefix of `ab`.
example : ¬ IsMaximalMunchToken rules ['a', 'b'] ['b'] 4 := by
  rw [isMaximalMunchToken_iff]
  decide

-- Empty output succeeds on empty input, with or without rules.
example : IsMaximalMunchTokenization rules [] [] ∧
    IsMaximalMunchTokenization ([] : List (RegularExpression Char × Nat)) [] [] := by
  simp only [isMaximalMunchTokenization_nil_iff, and_self]

-- An epsilon rule cannot emit a token even when it is the only matching rule.
example : ¬ IsMaximalMunchTokenization rules [] [([], 0)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff, List.drop, List.length_nil]
  decide

-- This rule matches both ε and `a`; only the consuming match can supply a token.
private def nullableRules : List (RegularExpression Char × Nat) := [(1 + char 'a', 1)]

private theorem nullable_consumes_a :
    IsMaximalMunchTokenization nullableRules ['a'] [(['a'], 1)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff]
  decide

-- On input `b` the only matching prefix is ε, but it cannot supply a token.
private theorem nullable_does_not_emit_epsilon :
    ([] : List Char) ∈ (1 + char 'a').matches' ∧ ['b'] ∉ (1 + char 'a').matches' ∧
      ¬ IsMaximalMunchToken nullableRules ['b'] [] 1 := by
  simp only [isMaximalMunchToken_iff]
  decide

-- Taking `ab` out of `abc` leaves `c`, and a proposed finish cannot ignore it.
example : ¬ IsMaximalMunchTokenization rules ['a', 'b', 'c'] [(['a', 'b'], 2)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff, List.drop, List.length_cons, List.length_nil]
  decide

-- With rules for `a`, `ab`, and `bc`, greedy `ab` leaves `c` unmatched.
-- The otherwise valid split `a` then `bc` must not be used as a fallback.
example : ¬ IsMaximalMunchTokenization
    [(char 'a', 1), (char 'a' * char 'b', 2), (char 'b' * char 'c', 3)]
    ['a', 'b', 'c'] [(['a'], 1), (['b', 'c'], 3)] := by
  simp only [isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff]
  decide

private def greedyRules : List (RegularExpression Char × Nat) :=
  [(char 'a', 1), (char 'a' * char 'b', 2), (char 'b' * char 'c', 3)]

-- The first token must consume `ab`; none of the rules can consume the remaining `c`.
private theorem abc_has_no_full_tokenization :
    ¬ ∃ ts, IsMaximalMunchTokenization greedyRules ['a', 'b', 'c'] ts := by
  rintro ⟨ts, h⟩
  cases ts with
  | nil => exact (by decide : ['a', 'b', 'c'] ≠ []) (isMaximalMunchTokenization_nil_iff.mp h)
  | cons t ts =>
    obtain ⟨p, label⟩ := t
    obtain ⟨hfirst, htail⟩ := isMaximalMunchTokenization_cons_iff.mp h
    obtain ⟨_, hp, i, _, hmatch, _, hlong⟩ := isMaximalMunchToken_iff.mp hfirst
    have hle : 2 ≤ p.length := hlong (2 : Fin 4) (1 : Fin 3) (by decide)
    have hmatches : ∀ (n : Fin 4) (j : Fin greedyRules.length),
        ['a', 'b', 'c'].take n.val ∈ (greedyRules[j.val]'j.isLt).1.matches' → n.val ≤ 2 := by
      decide
    have hlen : p.length ≤ 3 := (List.prefix_iff_eq_take.mpr hp).length_le
    let n : Fin 4 := ⟨p.length, Nat.lt_succ_of_le hlen⟩
    have hmatch' : ['a', 'b', 'c'].take n.val ∈ greedyRules[i].1.matches' := hp ▸ hmatch
    have htwo : p.length = 2 := le_antisymm (hmatches n i hmatch') hle
    have hab : p = ['a', 'b'] := by
      rw [htwo] at hp
      exact hp
    subst p
    have hrest : IsMaximalMunchTokenization greedyRules ['c'] ts := htail
    cases ts with
    | nil => exact (by decide : ['c'] ≠ []) (isMaximalMunchTokenization_nil_iff.mp hrest)
    | cons u us =>
      obtain ⟨q, other⟩ := u
      obtain ⟨_, hq, j, _, hm, _, _⟩ :=
        isMaximalMunchToken_iff.mp (isMaximalMunchTokenization_cons_iff.mp hrest).1
      have hnone : ∀ (k : Fin 2) (j : Fin greedyRules.length),
          ['c'].take k.val ∉ (greedyRules[j.val]'j.isLt).1.matches' := by decide
      have hlen' : q.length ≤ 1 := (List.prefix_iff_eq_take.mpr hq).length_le
      exact hnone ⟨q.length, Nat.lt_succ_of_le hlen'⟩ j (hq ▸ hm)

-- With no rules, there is no token on nonempty input.
example : ¬ IsMaximalMunchToken ([] : List (RegularExpression Char × Nat)) ['a'] ['a'] 0 := by
  rw [isMaximalMunchToken_iff]
  decide

-- Client: the independently verified output determines any other full tokenization.
example {ts : List (List Char × Nat)} (h : IsMaximalMunchTokenization rules ['a', 'b', 'a'] ts) :
    ts = [(['a', 'b'], 2), (['a'], 1)] :=
  maximalMunchTokenization_unique h aba_tokenizes

end Cslib.Language.Lexing
