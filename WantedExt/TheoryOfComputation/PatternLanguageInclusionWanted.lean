/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.DA.EncodedDFA
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Language
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List

/-!
# Inclusion of pattern languages is undecidable, with and without regular constraints

The statement is registered here as a `theorem_wanted`. Patterns are nonempty
words over letters and variables (`ℕ`), substitutions are given by their values
on variables, and each regular constraint is given by an encoded DFA
(`Cslib.Automata.EncodedDFA`), as the source requires of its inputs. The
undecidability proofs are large reductions, so the theorem is left as a
`theorem_wanted`.
-/

@[expose] public section

namespace Cslib.PatternLanguageInclusionWanted

open Cslib.Automata Cslib.Decidability

/-- Applying a substitution to a pattern word: letters are kept, each variable is replaced by its
image word, and the results are concatenated. A substitution is given by its values `f` on
variables; the morphism condition `h(a) = a` on letters is built in. The source works over a
nonempty finite terminal alphabet; here `T` is any type.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def substWord {T : Type} (f : ℕ → List T) (p : List (T ⊕ ℕ)) : List T :=
  (p.map fun s ↦ Sum.elim (fun a ↦ [a]) f s).flatten

/-- The erasing pattern language `L_E(p)`: the words obtained by applying arbitrary substitutions to
`p`. Nowotka and Wiedenhöft work over a nonempty finite terminal alphabet and define this for
patterns, which are nonempty words; here `T` is any type and `p` any list, so the empty list gives
the language containing only the empty word.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def erasingLanguage {T : Type} (p : List (T ⊕ ℕ)) : Language T :=
  {w | ∃ f : ℕ → List T, substWord f p = w}

/-- The non-erasing pattern language `L_NE(p)`: the words obtained by substitutions mapping every
variable occurring in `p` to a nonempty word. Nowotka and Wiedenhöft work over a nonempty finite
terminal alphabet and define this for patterns, which are nonempty words; here `T` is any type and
`p` any list, so the empty list gives the language containing only the empty word.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def nonErasingLanguage {T : Type} (p : List (T ⊕ ℕ)) : Language T :=
  {w | ∃ f : ℕ → List T,
    (∀ s ∈ p, ∀ x : ℕ, s = Sum.inr x → f x ≠ []) ∧ substWord f p = w}

/-- The regular language constraining variable `x`: the language of the first encoded DFA listed for
`x` in `C`, or all words when `x` is unconstrained (the source's default `r(x) = Σ*`). The source
assigns each variable a single regular language `r(x)`; here that assignment is encoded by a finite
list of DFAs, and only the first entry for `x` counts.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def constraintLang {T : Type} [DecidableEq T] (C : List (ℕ × EncodedDFA T))
    (x : ℕ) : Language T :=
  match C.find? (fun e ↦ decide (e.1 = x)) with
  | some e => e.2.language
  | none => Set.univ

/-- The erasing pattern language with regular constraints `L_E(p, r_p)`: the words obtained by
`r_p`-valid substitutions, mapping every variable occurring in `p` into its constraint language.
Nowotka and Wiedenhöft work over a nonempty finite terminal alphabet and define this for patterns,
which are nonempty words; here `T` is any type and `p` any list, so the empty list gives the
language containing only the empty word.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def erasingConstrainedLanguage {T : Type} [DecidableEq T]
    (p : List (T ⊕ ℕ)) (C : List (ℕ × EncodedDFA T)) : Language T :=
  {w | ∃ f : ℕ → List T,
    (∀ s ∈ p, ∀ x : ℕ, s = Sum.inr x → f x ∈ constraintLang C x) ∧
    substWord f p = w}

/-- The non-erasing pattern language with regular constraints `L_NE(p, r_p)`: the words obtained by
`r_p`-valid substitutions mapping every variable occurring in `p` to a nonempty word of its
constraint language. Nowotka and Wiedenhöft work over a nonempty finite terminal alphabet and define
this for patterns, which are nonempty words; here `T` is any type and `p` any list, so the empty
list gives the language containing only the empty word.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public def nonErasingConstrainedLanguage {T : Type} [DecidableEq T]
    (p : List (T ⊕ ℕ)) (C : List (ℕ × EncodedDFA T)) : Language T :=
  {w | ∃ f : ℕ → List T,
    (∀ s ∈ p, ∀ x : ℕ, s = Sum.inr x → f x ≠ [] ∧ f x ∈ constraintLang C x) ∧
    substWord f p = w}

/-- A pattern as input to the decision problems: a nonempty word over letters and variables (source:
`Pat_Σ`). The source's terminal alphabet is nonempty and finite; here `T` is any type.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public abbrev Pattern (T : Type) : Type := {p : List (T ⊕ ℕ) // p ≠ []}

/-- A pattern with regular constraints as input (source: `Pat_{Σ,C_Reg}`): a nonempty word over
letters and variables paired with a list of constraints, each a variable with an encoded DFA for its
constraint language. A variable absent from the list is unconstrained (all words), and the first
entry for a repeated variable wins (`constraintLang`). The source's terminal alphabet is
nonempty and finite; here `T` is any type.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public abbrev ConstrainedPattern (T : Type) : Type :=
  {p : List (T ⊕ ℕ) // p ≠ []} × List (ℕ × EncodedDFA T)

/-- A terminal-free pattern with regular constraints as input: a nonempty word of variables over `ℕ`
paired with a list of constraints, each a variable with an encoded DFA; a variable absent from the
list is unconstrained (all words), and the first entry for a repeated variable wins. The word is
evaluated as a pattern by embedding each variable with `Sum.inr`. The source's terminal
alphabet is nonempty and finite; here `T` is any type.
Source: D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern
languages with regular constraints is undecidable", Theoretical Computer
Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1). -/
public abbrev TerminalFreeConstrainedPattern (T : Type) : Type :=
  {p : List ℕ // p ≠ []} × List (ℕ × EncodedDFA T)

/-- Nonempty lists form a primitive-recursive subset of lists. -/
theorem primrecPred_ne_nil {α : Type*} [Primcodable α] :
    PrimrecPred (fun l : List α => l ≠ []) := by
  have h : PrimrecPred (fun l : List α => l.length = 0) :=
    PrimrecRel.comp Primrec.eq Primrec.list_length (Primrec.const 0)
  exact PrimrecPred.of_eq (PrimrecPred.not h) fun l => by
    simp [List.length_eq_zero_iff]

/-- Patterns, as nonempty words, are primcodable, via the primitive-recursive
nonemptiness test. -/
instance instPrimcodableNeNilList {α : Type*} [Primcodable α] [DecidableEq α] :
    Primcodable {l : List α // l ≠ []} :=
  Primcodable.subtype primrecPred_ne_nil

/-- Inclusion of pattern languages is undecidable for every alphabet with at
least two letters, for erasing and non-erasing languages alike, and so is
inclusion of patterns with regular constraints, in general and restricted to
terminal-free patterns. Finiteness of the alphabet is the source's standing
"alphabet" hypothesis; patterns are nonempty and each regular constraint is
given by a finite automaton, as the source requires of its inputs.
Sources: Theorem 2 (pattern-language inclusion) and Corollary 3 (inclusion
with regular constraints) of Section 2.2 in D. Nowotka and M. Wiedenhöft, "The
equivalence problem of E-pattern languages with regular constraints is
undecidable", Theoretical Computer Science 1083 (2026), article 116126
(conference version in Implementation and Application of Automata (CIAA 2024),
Lecture Notes in Computer Science, pp. 276-288), read in arXiv:2411.07275v1;
Theorem 2 is due to Jiang et al. for unbounded alphabets and to Freydenberger
and Reidenbach, and later work, for fixed alphabets. -/
public theorem_wanted pattern_language_inclusion_undecidable {T : Type}
    [Fintype T] [DecidableEq T] [Primcodable T] (hcard : 2 ≤ Fintype.card T) :
    (¬ TM2Decidable fun g : Pattern T × Pattern T ↦
      erasingLanguage g.1.val ≤ erasingLanguage g.2.val)
    ∧ (¬ TM2Decidable fun g : Pattern T × Pattern T ↦
      nonErasingLanguage g.1.val ≤ nonErasingLanguage g.2.val)
    ∧ (¬ TM2Decidable fun g : ConstrainedPattern T × ConstrainedPattern T ↦
      erasingConstrainedLanguage g.1.1.val g.1.2 ≤
        erasingConstrainedLanguage g.2.1.val g.2.2)
    ∧ (¬ TM2Decidable fun g : ConstrainedPattern T × ConstrainedPattern T ↦
      nonErasingConstrainedLanguage g.1.1.val g.1.2 ≤
        nonErasingConstrainedLanguage g.2.1.val g.2.2)
    ∧ (¬ TM2Decidable fun g :
      TerminalFreeConstrainedPattern T × TerminalFreeConstrainedPattern T ↦
      erasingConstrainedLanguage (g.1.1.val.map Sum.inr) g.1.2 ≤
        erasingConstrainedLanguage (g.2.1.val.map Sum.inr) g.2.2)
    ∧ (¬ TM2Decidable fun g :
      TerminalFreeConstrainedPattern T × TerminalFreeConstrainedPattern T ↦
      nonErasingConstrainedLanguage (g.1.1.val.map Sum.inr) g.1.2 ≤
        nonErasingConstrainedLanguage (g.2.1.val.map Sum.inr) g.2.2)

end Cslib.PatternLanguageInclusionWanted
