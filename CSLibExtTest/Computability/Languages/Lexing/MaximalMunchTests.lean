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

-- With no rules, there is no token on nonempty input.
example : ¬ IsMaximalMunchToken ([] : List (RegularExpression Char × Nat)) ['a'] ['a'] 0 := by
  rw [isMaximalMunchToken_iff]
  decide

-- Client: the independently verified output determines any other full tokenization.
example {ts : List (List Char × Nat)} (h : IsMaximalMunchTokenization rules ['a', 'b', 'a'] ts) :
    ts = [(['a', 'b'], 2), (['a'], 1)] :=
  maximalMunchTokenization_unique h aba_tokenizes

end Cslib.Language.Lexing
