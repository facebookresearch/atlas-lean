/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Ambiguity

/-!
# Parsers and recognizers

A parser for words over `T` either rejects or returns a semantic value in `V`. Its soundness and
completeness are expressed against a relation saying which values a word may derive. Erasing the
returned value gives a Boolean recognizer for the grammar language when that relation describes
exactly the grammar's derivations.

For parse results represented by leftmost derivation traces, an unambiguous grammar has at most one
valid trace for each word. Thus a sound and complete parser must return that trace. The erased
recognizer has only a Boolean result; reconstructing a parse witness is a separate operation.

The two bridge results are registered here as `theorem_wanted`s.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ParsersAndRecognizersWanted

open Cslib.Language

variable {T V : Type*}

/-- A parser either rejects an input word or returns a semantic value.
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Sections 2.1--2.3 and 3. -/
public abbrev Parser (T V : Type*) := List T → Option V

/-- A parser is sound for a semantic relation when every value it returns is related to its input.
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Theorem 1. -/
public def ParserSound (p : Parser T V) (derivesValue : List T → V → Prop) : Prop :=
  ∀ w v, p w = some v → derivesValue w v

/-- A parser is complete for a language when it returns some value for every word in that
language.
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Theorem 3. -/
public def ParserComplete (p : Parser T V) (L : Language T) : Prop :=
  ∀ w, w ∈ L → ∃ v, p w = some v

/-- Erase the semantic value returned by a parser, accepting exactly when the parser returns one. -/
public def eraseParser (p : Parser T V) (w : List T) : Bool :=
  (p w).isSome

/-- A Boolean procedure recognizes a language when it returns `true` exactly on its words. -/
public def Recognizes (recognizer : List T → Bool) (L : Language T) : Prop :=
  ∀ w, recognizer w = true ↔ w ∈ L

/-- **Erasing a sound and complete parser gives a recognizer.** Let `g` be a
context-free grammar and let `derivesValue w v` mean that a derivation of `w` in `g` produces
semantic value `v`. If these
semantic derivations exist exactly for the words in `g.language`, then erasing the result of any
sound and complete parser recognizes `g.language`.

Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Sections 2.1--2.3 and 3. -/
public theorem_wanted eraseParser_recognizes {g : ContextFreeGrammar T}
    (derivesValue : List T → V → Prop) (p : Parser T V)
    (hderives : ∀ w, w ∈ g.language ↔ ∃ v, derivesValue w v)
    (hsound : ParserSound p derivesValue) (hcomplete : ParserComplete p g.language) :
    Recognizes (eraseParser p) g.language

/-- A parse trace is a leftmost derivation from the initial nonterminal. Such traces are the
formal parse witnesses used by `Cslib.Language.IsAmbiguous`. -/
public def IsParseTrace (g : ContextFreeGrammar T) (w : List T)
    (rules : List (ContextFreeRule T g.NT)) : Prop :=
  LeftDerivation g [Symbol.nonterminal g.initial] w rules

/-- **A parser for an unambiguous grammar returns the unique parse.** If a context-free grammar is
unambiguous and a parser is sound and complete for its leftmost derivation traces, then on every
valid trace the parser returns that same trace. Thus, on every generated word, the parser's output
is determined by the grammar alone.

Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
the abstract and Section 2.3; the uniqueness bridge follows directly from soundness and
unambiguity. -/
public theorem_wanted parser_returns_unique_trace {g : ContextFreeGrammar T}
    (p : Parser T (List (ContextFreeRule T g.NT)))
    (hsound : ParserSound p (IsParseTrace g))
    (hcomplete : ParserComplete p g.language)
    (hunambiguous : ¬ IsAmbiguous g) {w : List T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : IsParseTrace g w rules) :
    p w = some rules

end Cslib.ParsersAndRecognizersWanted
