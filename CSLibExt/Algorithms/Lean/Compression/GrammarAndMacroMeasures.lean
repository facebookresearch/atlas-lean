/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation

/-!
# Grammar size `g` and bidirectional macro scheme size `b`

Two repetitiveness measures of a finite string `T`:

- `smallestSLPSize T`, the number of rules of a smallest straight-line program for `T`
  (the measure `g` of Kempa and Prezza, Section 2, where an SLP is a collage system with only
  the rules `X → a` and `X → A B`, and the size of a collage system is its number of rules);
- `macroSchemeSize T`, the least number of phrases of a bidirectional macro scheme for `T`
  (the measure `b` of Navarro, Section 3.3).

Strings are lists, and positions and nonterminals are zero-based.

Sources: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, pp. 827–840, doi:10.1145/3188745.3188814, Section 2 (collage systems and SLPs),
arXiv:1710.10964v4; G. Navarro, *Indexing Highly Repetitive String Collections, Part I:
Repetitiveness Measures*, ACM Computing Surveys 54(2) (2021), Article 29,
doi:10.1145/3434399, Section 3.3, arXiv:2004.02781.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Compression

universe u

variable {α : Type u}

/-- **Rule of a straight-line program.** The rules of a straight-line program are numbered
`0, 1, …`; the rule numbered `k` defines the nonterminal `k`. A rule either expands its
nonterminal to the letter `a` (`letter a`, the rule `X → a`) or to the concatenation of the
expansions of the nonterminals `left` and `right` (`pair left right`, the rule `X → Y Z`). -/
inductive SLPRule (α : Type u) where
  /-- The rule `X → a`: the nonterminal expands to the letter `a`. -/
  | letter (a : α)
  /-- The rule `X → Y Z`, with `Y` the nonterminal `left` and `Z` the nonterminal `right`. -/
  | pair (left right : ℕ)
  deriving DecidableEq

namespace SLPRule

/-- Every nonterminal the rule uses is smaller than `k`: always for `letter a`, and both `left`
and `right` smaller than `k` for `pair left right`. -/
def usesOnlyBelow : SLPRule α → ℕ → Bool
  | letter _, _ => true
  | pair left right, k => decide (left < k) && decide (right < k)

/-- The expansion of a rule, given the list `earlier` of the expansions of the nonterminals
`0, 1, …`: the one-letter list `[a]` for `letter a`, and the concatenation of the expansions of
`left` and `right` for `pair left right` (an index outside `earlier` reads as the empty list,
which never happens in a valid program). -/
def expand (earlier : List (List α)) : SLPRule α → List α
  | letter a => [a]
  | pair left right => earlier.getD left [] ++ earlier.getD right []

end SLPRule

/-- **Straight-line program.** A list of rules, the rule at index `k` defining the nonterminal
`k`, together with a start nonterminal `start`. -/
structure SLP (α : Type u) where
  /-- The rules; the rule at index `k` defines the nonterminal `k`. -/
  rules : List (SLPRule α)
  /-- The start nonterminal. -/
  start : ℕ

namespace SLP

/-- A straight-line program is valid when its start nonterminal has a rule and the rule of
every nonterminal `k` uses only nonterminals smaller than `k`. -/
def IsValid (G : SLP α) : Prop :=
  G.start < G.rules.length ∧ ∀ k (h : k < G.rules.length), G.rules[k].usesOnlyBelow k = true

/-- Validity of a straight-line program is decidable. -/
instance instDecidableIsValid [DecidableEq α] (G : SLP α) : Decidable G.IsValid := by
  unfold IsValid; infer_instance

/-- The expansions of the nonterminals, in order: the expansion of nonterminal `k` is computed
from the expansions of the nonterminals before it. -/
def expansions (G : SLP α) : List (List α) :=
  G.rules.foldl (fun earlier r => earlier ++ [r.expand earlier]) []

/-- The string a straight-line program generates: the expansion of its start nonterminal. -/
def generated (G : SLP α) : List α :=
  G.expansions.getD G.start []

/-- The size of a straight-line program: its number of rules. -/
def size (G : SLP α) : ℕ :=
  G.rules.length

/-- `G` is a straight-line program for `T`: it is valid and generates `T`. -/
def IsSLPFor (G : SLP α) (T : List α) : Prop :=
  G.IsValid ∧ G.generated = T

/-- Being a straight-line program for a given string is decidable. -/
instance instDecidableIsSLPFor [DecidableEq α] (G : SLP α) (T : List α) :
    Decidable (G.IsSLPFor T) := by
  unfold IsSLPFor; infer_instance

end SLP

/-- **Smallest straight-line program size `g(T)`.** The least number of rules of a straight-line
program for `T`: a valid program (one rule `X → a` or `X → Y Z` per nonterminal, each right side
using only earlier nonterminals) whose start nonterminal expands to `T`.

This is the measure `g` of Kempa and Prezza, Section 2, where an SLP is a collage system with
only the rules `X → a` and `X → A B` and the size of a collage system is its number of rules.
Navarro, Section 3.4, measures `g` instead as the total right-side length of a smallest grammar.

Every expansion is nonempty, so no program generates the empty list, and the infimum of the
empty set makes `smallestSLPSize [] = 0`.

Sources: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, doi:10.1145/3188745.3188814, Section 2, arXiv:1710.10964v4; G. Navarro, *Indexing
Highly Repetitive String Collections, Part I: Repetitiveness Measures*, ACM Computing Surveys
54(2) (2021), doi:10.1145/3434399, Section 3.4, arXiv:2004.02781. -/
noncomputable def smallestSLPSize (T : List α) : ℕ :=
  sInf {n | ∃ G : SLP α, G.IsSLPFor T ∧ G.size = n}

/-- **Phrase of a bidirectional macro scheme.** A phrase of `length` consecutive positions,
either an explicit letter (`source = none`) or a copy of the positions
`s, s + 1, …, s + length - 1` (`source = some s`). -/
structure MacroPhrase where
  /-- The number of positions of the phrase. -/
  length : ℕ
  /-- `none` for an explicit letter, `some s` for a copy of the positions starting at `s`. -/
  source : Option ℕ
  deriving DecidableEq

namespace MacroPhrase

/-- The zero-based start of the phrase at index `k`: the total length of the phrases before
it. -/
def start (phrases : List MacroPhrase) (k : ℕ) : ℕ :=
  ((phrases.take k).map MacroPhrase.length).sum

/-- The copy pointer `f`: position `p` lies in the copied phrase at some index `k`, with source
`s`, and `q` is the matching position `s + (p - start)` of that source. -/
def PointsTo (phrases : List MacroPhrase) (p q : ℕ) : Prop :=
  ∃ k : Fin phrases.length, ∃ s : ℕ, phrases[k].source = some s ∧
    start phrases k ≤ p ∧ p < start phrases k + phrases[k].length ∧
      q = s + (p - start phrases k)

/-- Position `p` is the position of an explicit-letter phrase. -/
def IsExplicitAt (phrases : List MacroPhrase) (p : ℕ) : Prop :=
  ∃ k : Fin phrases.length, phrases[k].source = none ∧ start phrases k = p

end MacroPhrase

open MacroPhrase in
/-- **Bidirectional macro scheme.** The phrases factorize `T` (their lengths add up to the
length of `T`), every phrase is nonempty, an explicit phrase is a single letter, a copied
phrase with source `s` equals the substring of `T` of the same length starting at `s` (which
lies inside `T`, to the left or to the right of the phrase, overlaps allowed), and following the
copy pointers from every position of `T` reaches an explicit position.

This is Navarro's definition, Section 3.3, after Storer and Szymanski: the function `f` with
`f(i) = 0` at an explicit symbol and `f(i + t) = f(i) + t` along a copied phrase `S[i..j]`, and
the scheme valid when every position `i` has some `k > 0` with `f^k(i) = 0`. Here an explicit
position is the end of a chain, so a chain reaching it in zero or more pointer steps is one
reaching `0` in one more step.

Source: G. Navarro, *Indexing Highly Repetitive String Collections, Part I: Repetitiveness
Measures*, ACM Computing Surveys 54(2) (2021), doi:10.1145/3434399, Section 3.3,
arXiv:2004.02781. -/
def IsBidirectionalMacroScheme (T : List α) (phrases : List MacroPhrase) : Prop :=
  (phrases.map MacroPhrase.length).sum = T.length ∧
    (∀ k : Fin phrases.length,
      0 < phrases[k].length ∧
        (phrases[k].source = none → phrases[k].length = 1) ∧
        ∀ s, phrases[k].source = some s →
          s + phrases[k].length ≤ T.length ∧
            (T.drop s).take phrases[k].length =
              (T.drop (start phrases k)).take phrases[k].length) ∧
    ∀ p < T.length, ∃ q, Relation.ReflTransGen (PointsTo phrases) p q ∧ IsExplicitAt phrases q

/-- **Bidirectional macro scheme size `b(T)`.** The least number of phrases of a bidirectional
macro scheme for `T` (`IsBidirectionalMacroScheme`).

Source: G. Navarro, *Indexing Highly Repetitive String Collections, Part I: Repetitiveness
Measures*, ACM Computing Surveys 54(2) (2021), doi:10.1145/3434399, Section 3.3,
arXiv:2004.02781. -/
noncomputable def macroSchemeSize (T : List α) : ℕ :=
  sInf {n | ∃ phrases : List MacroPhrase, IsBidirectionalMacroScheme T phrases ∧
    phrases.length = n}

end Cslib.Algorithms.Lean.Compression
