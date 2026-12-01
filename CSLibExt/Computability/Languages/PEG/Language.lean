/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PEG.BigStep
public import Mathlib.Computability.Language

/-!
# Parsing expression languages

Matching, failing, and handling are existential queries on the step-counted
interpretation. A grammar is complete when its start expression handles every
input. Its language consists of the inputs on which the start expression
succeeds, not only those it consumes entirely. This module also gives the
ordered terminal choice used to desugar the any-terminal expression.

## References

* Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*,
  Proceedings of POPL 2004, pp. 111–122, §3.2 (desugaring character classes and `.`),
  §3.3 (matching, failing, handling, and completeness), and §3.4 (definitions of
  the language of a grammar and of parsing expression languages),
  <https://bford.info/pub/lang/peg.pdf>.
-/

public section

namespace Cslib.PEG

variable {T N : Type*}

/-- **Matching.** In the interpretation determined by `rules`, `e` matches input `x` if there
is a finite successful derivation at some step count, consuming some prefix (possibly empty
or shorter than `x`). Source: Bryan Ford, POPL 2004, §3.3, matching. -/
def Matches (rules : N → Expr T N) (e : Expr T N) (x : List T) : Prop :=
  ∃ n p, Evaluates rules e x n (some p)

/-- **Failure.** In the interpretation determined by `rules`, `e` fails on `x` if it has a
finite derivation with outcome `none` at some step count. Having no derivation does not
count as failure. Source: Bryan Ford, POPL 2004, §3.3, failing. -/
def Fails (rules : N → Expr T N) (e : Expr T N) (x : List T) : Prop :=
  ∃ n, Evaluates rules e x n none

/-- **Handling an input.** In the interpretation determined by `rules`, `e` handles `x` if it
matches `x` or explicitly fails on `x`. Source: Bryan Ford, POPL 2004, §3.3, handling. -/
def Handles (rules : N → Expr T N) (e : Expr T N) (x : List T) : Prop :=
  Matches rules e x ∨ Fails rules e x

variable [Finite T]

/-- **Complete grammar.** A grammar over a finite terminal alphabet is complete if its start
expression handles every input in its interpretation, including the empty input. It need not
match every input. Source: Bryan Ford, POPL 2004, §3.3, completeness. -/
def Grammar.Complete (g : Grammar T) : Prop :=
  ∀ x, Handles g.rules g.start x

/-- **Language of a parsing expression grammar.** For a grammar over a finite terminal alphabet,
`g.language` consists of input words matched by its start expression in its interpretation. The
success need not consume the entire input. Source: Bryan Ford, POPL 2004, §3.4, definition of
`L(G)`. -/
def Grammar.language (g : Grammar T) : Language T :=
  {x | Matches g.rules g.start x}

/-- **Parsing expression language.** A language over a finite terminal alphabet is a parsing
expression language if it is the language of some PEG over that same alphabet. Source:
Bryan Ford, POPL 2004, §3.4, definition of a PEL. -/
def IsParsingExpressionLanguage (L : Language T) : Prop :=
  ∃ g : Grammar T, g.language = L

/-- **Membership by a successful start derivation.** A word belongs to the language of a PEG
`g` over a finite terminal alphabet exactly when some evaluation of its start expression on
that word yields `some p` at some step count, for a prefix `p` not required to equal the word. -/
theorem Grammar.mem_language_iff {g : Grammar T} {x : List T} :
    x ∈ g.language ↔ ∃ n p, Evaluates g.rules g.start x n (some p) :=
  Iff.rfl

/-- **Completeness by existence of derivations.** A PEG over a finite terminal alphabet is
complete exactly when every input admits a finite evaluation of the start expression, with
some step count and either outcome (success or explicit failure). -/
theorem Grammar.complete_iff {g : Grammar T} :
    g.Complete ↔ ∀ x, ∃ n o, Evaluates g.rules g.start x n o := by
  constructor
  · intro h x
    rcases h x with ⟨n, p, h⟩ | ⟨n, h⟩
    · exact ⟨n, some p, h⟩
    · exact ⟨n, none, h⟩
  · intro h x
    obtain ⟨n, o, ho⟩ := h x
    cases o with
    | none => exact Or.inr ⟨n, ho⟩
    | some p => exact Or.inl ⟨n, p, ho⟩

/-- **A PEG recognizes a parsing expression language.** The language of any grammar over a
finite terminal alphabet is a parsing expression language over that alphabet. -/
theorem Grammar.isParsingExpressionLanguage_language (g : Grammar T) :
    IsParsingExpressionLanguage g.language :=
  ⟨g, rfl⟩

omit [Finite T] in
/-- **Ordered terminal choice.** Turn a list of terminals into a right-associated prioritized
choice of their terminal expressions, in list order. A singleton is just its terminal; the
empty list is `!ε` (always fails). For `.`, use any listing of all terminals without repetitions;
the order can affect step counts. Source: Bryan Ford, POPL 2004, §3.2, which desugars `.` and
character classes into ordered choices of the listed terminals. Ford does not specify the nullary
case; encoding the empty list as `!ε` is a local convention. -/
def Expr.terminalChoice : List T → Expr T N
  | [] => .not .epsilon
  | [a] => .terminal a
  | a :: b :: bs => .choice (.terminal a) (terminalChoice (b :: bs))

omit [Finite T] in
/-- **A listed initial terminal can be consumed.** If the first symbol `a` of an input occurs
in the terminal list, the ordered choice consumes `[a]` at some step count, for any rule
function. -/
theorem Expr.terminalChoice_success {rules : N → Expr T N} {a : T} (x : List T)
    {letters : List T} (ha : a ∈ letters) :
    ∃ n, Evaluates rules (terminalChoice letters) (a :: x) n (some [a]) := by
  classical
  induction letters with
  | nil => simp at ha
  | cons b bs ih =>
    rcases bs with _ | ⟨c, cs⟩
    · have hab : a = b := List.mem_singleton.mp ha
      subst b
      exact ⟨1, Evaluates.terminalSuccess a x⟩
    · by_cases hab : a = b
      · subst b
        exact ⟨2, Evaluates.choiceLeft (p := [a]) (y := x) (Evaluates.terminalSuccess a x)⟩
      · have hmem : a ∈ c :: cs := (List.mem_cons.mp ha).resolve_left hab
        obtain ⟨n, hn⟩ := ih hmem
        refine ⟨1 + n + 1, Evaluates.choiceRight (Evaluates.terminalFailure ?_) hn⟩
        exact fun h ↦ hab (Option.some.inj h)

omit [Finite T] in
/-- **No listed initial terminal gives failure.** If no terminal in the list is the first
symbol of `x` (including when `x` or the list is empty), the ordered choice fails after
finitely many steps, for any rule function. -/
theorem Expr.terminalChoice_failure {rules : N → Expr T N} (x : List T)
    {letters : List T} (h : ∀ a ∈ letters, x.head? ≠ some a) :
    ∃ n, Evaluates rules (terminalChoice letters) x n none := by
  induction letters with
  | nil => exact ⟨2, Evaluates.notFailure (p := []) (y := x) (Evaluates.epsilon x)⟩
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    rcases as with _ | ⟨b, bs⟩
    · exact ⟨1, Evaluates.terminalFailure ha⟩
    · obtain ⟨n, hn⟩ := ih (fun c hc ↦ h c (List.mem_cons_of_mem a hc))
      exact ⟨1 + n + 1, Evaluates.choiceRight (Evaluates.terminalFailure ha) hn⟩

end Cslib.PEG
