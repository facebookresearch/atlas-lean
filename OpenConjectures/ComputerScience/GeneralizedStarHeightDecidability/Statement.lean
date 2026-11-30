/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Imported from formal-math with the original source and Apache-2.0 notice retained below.
The ATLAS integration adds this header; see OpenConjectures/SOURCES.md.
-/

/-
Copyright (c) 2026 The formal-math Contributors.
SPDX-License-Identifier: Apache-2.0

Module: OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability.Statement
Final statement: decidability of bounded generalized star height for regular languages.

Sources: Brzozowski, "Open problems about regular languages", in Formal Language Theory:
Perspectives and Open Problems, Academic Press, 1980, pp. 23-47;
Pin, Straubing and Thérien, "Some results on the generalized star-height problem",
Information and Computation 101 (1992), 219-250;
Sakarovitch, Elements of Automata Theory, Cambridge University Press, 2009, p. 171;
Pin, "Open problems about regular languages, 35 years later", 2017, HAL hal-01614375;
Pierron, "Induction Schemes: From Language Separation to Graph Colorings", PhD thesis,
Université de Bordeaux, 2019, §3.1: the generalized star-height problem is not known
to be decidable (the exact excerpt is pinned in the sibling GeneralizedStarHeight
entry's SourceAudit.json).
The problem's open status is NOT independently reverified as of 2026: the newest
verified source above is Pierron 2019, and no publication newer than 2019 was found
that re-certifies the decidability question as open. The registry therefore records
the status as `unknown`, with the last verified discussion in 2019.

Model: a regular language is presented by an ordinary regular expression over a finite
alphabet `Fin n` (every finite alphabet is of this form up to isomorphism), and the bound
`k` is a natural number. `Cslib.Language.HasGenHeightLe L k` says `L` is denoted by a
generalized regular expression (ordinary regular expressions plus complement) whose
nesting depth of Kleene stars is at most `k`.

Decidability is stated as the existence of a genuinely computable decider, not as a
bare `DecidablePred` instance: `Nonempty (DecidablePred P)` would be vacuous, since
classical choice supplies a `DecidablePred` instance for every predicate. Here the
decider is a function `ℕ → Bool` required to be `Computable` in Mathlib's sense
(existence of a partial-recursive code, not classical choice), with a correctness
theorem on explicit natural-number codes of the inputs. The encoding is injective
(proved below), so the decider decides exactly the stated problem: two inputs share a
code only if they are the same input, and every input has a code.
-/

import CSLibExt.Computability.Languages.GeneralizedRegularExpression
import Mathlib.Computability.RE

namespace OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability

/-- Gödel numbering of ordinary regular expressions over `Fin n`, by Cantor pairing.
Every constructor is `Nat.pair tag payload` with a distinct tag, so the encoding is
injective by injectivity of `Nat.pair` (`Nat.pair_eq_pair`); characters are encoded by
their `Fin.val`. The alphabet size `n` is not part of this code; the input encoding
below records it separately. -/
def encodeRegExpr {n : ℕ} : RegularExpression (Fin n) → ℕ
  | .zero => Nat.pair 0 0
  | .epsilon => Nat.pair 1 0
  | .char a => Nat.pair 2 a.val
  | .plus e₁ e₂ => Nat.pair 3 (Nat.pair (encodeRegExpr e₁) (encodeRegExpr e₂))
  | .comp e₁ e₂ => Nat.pair 4 (Nat.pair (encodeRegExpr e₁) (encodeRegExpr e₂))
  | .star e => Nat.pair 5 (encodeRegExpr e)

/-- The Gödel numbering of regular expressions is injective. -/
theorem encodeRegExpr_injective {n : ℕ} :
    Function.Injective (encodeRegExpr (n := n)) := by
  intro e₁ e₂ h
  induction e₁ generalizing e₂ with
  | zero =>
    cases e₂ with
    | zero => rfl
    | epsilon => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | char a => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | plus a b => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | comp a b => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | star a => simp [encodeRegExpr, Nat.pair_eq_pair] at h
  | epsilon =>
    cases e₂ with
    | zero => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | epsilon => rfl
    | char a => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | plus a b => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | comp a b => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | star a => simp [encodeRegExpr, Nat.pair_eq_pair] at h
  | char a =>
    cases e₂ with
    | zero => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | epsilon => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | char b =>
      simp [encodeRegExpr, Nat.pair_eq_pair] at h
      exact congrArg _ (Fin.ext h)
    | plus b c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | comp b c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | star b => simp [encodeRegExpr, Nat.pair_eq_pair] at h
  | plus a b iha ihb =>
    cases e₂ with
    | zero => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | epsilon => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | char c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | plus c d =>
      simp [encodeRegExpr, Nat.pair_eq_pair] at h
      rw [iha h.1, ihb h.2]
    | comp c d => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | star c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
  | comp a b iha ihb =>
    cases e₂ with
    | zero => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | epsilon => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | char c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | plus c d => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | comp c d =>
      simp [encodeRegExpr, Nat.pair_eq_pair] at h
      rw [iha h.1, ihb h.2]
    | star c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
  | star a ih =>
    cases e₂ with
    | zero => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | epsilon => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | char c => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | plus c d => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | comp c d => simp [encodeRegExpr, Nat.pair_eq_pair] at h
    | star c =>
      simp [encodeRegExpr, Nat.pair_eq_pair] at h
      rw [ih h]

/-- The code of a star-height input `(⟨n, e⟩, k)`: the alphabet size, the Gödel number
of the expression, and the bound, combined by Cantor pairing. -/
def encodeStarHeightInput (p : (Σ n : ℕ, RegularExpression (Fin n)) × ℕ) : ℕ :=
  Nat.pair p.1.1 (Nat.pair (encodeRegExpr p.1.2) p.2)

/-- The input encoding is injective. -/
theorem encodeStarHeightInput_injective : Function.Injective encodeStarHeightInput := by
  rintro ⟨⟨n, e⟩, k⟩ ⟨⟨m, e'⟩, k'⟩ h
  simp [encodeStarHeightInput, Nat.pair_eq_pair] at h
  obtain ⟨hn, henc, hk⟩ := h
  subst hn
  rw [encodeRegExpr_injective henc, hk]

/-- **The generalized star-height problem is decidable**: there is a computable
Bool-valued decider that, given the code of a regular language presented by an
ordinary regular expression over a finite alphabet and a bound `k`, returns `true`
exactly when the language has generalized star height at most `k`. -/
def generalizedStarHeightDecidable : Prop :=
  ∃ decideStarHeight : ℕ → Bool, Computable decideStarHeight ∧
    ∀ p : (Σ n : ℕ, RegularExpression (Fin n)) × ℕ,
      (decideStarHeight (encodeStarHeightInput p) = true ↔
        Cslib.Language.HasGenHeightLe p.1.2.matches' p.2)

end OpenConjectures.ComputerScience.GeneralizedStarHeightDecidability
