/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Dedup
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Nonemptiness of `∃*` context-free hypergrammars is in polynomial time

This module states Theorem 15 of Frenkel and Sheinvald (GandALF 2022): the
nonemptiness problem for context-free hypergrammars whose quantification
condition is purely existential is decidable in polynomial time.

A context-free hypergrammar couples a context-free grammar over tuple letters
with a quantifier prefix over word variables; its hyperlanguage is the set of
nonempty languages it derives. The definitions below (`CFHG`, `padInsert`,
`wordAssignment`, `sat`, `derives`, `hyperlanguage`, `IsExistsStar`) formalize
this semantics, and the encoded decision problem `cfhgNonempty` accepts exactly
the bitstring encodings of well-formed `∃*` hypergrammars with nonempty
hyperlanguage. The polynomial-time bound itself is a large construction, so it
is left as a `theorem_wanted`.
-/

@[expose] public section

namespace Cslib.ContextFreeHypergrammarWanted

/-- A hyperlanguage over `T` is a set of languages over `T`. -/
public abbrev Hyperlanguage (T : Type*) := Set (Language T)

/-- A context-free hypergrammar (CFHG) over the alphabet `T`: a finite set of
word variables `Fin k`, a quantification condition `quants` (`true` reads
`∃`, `false` reads `∀`), and an underlying context-free grammar `hat` over
the tuple alphabet of assignments `Fin k → Option T` (a letter or padding for
each variable; `none` is the padding symbol `#`, hence not in `T`). -/
public structure CFHG (T : Type*) where
  /-- Number of word variables; the variables are `Fin k`. -/
  k : ℕ
  /-- Quantification condition over the `k` variables. -/
  quants : Fin k → Bool
  /-- Underlying context-free grammar over the tuple alphabet. -/
  hat : ContextFreeGrammar (Fin k → Option T)

/-- Decidable equality of tuple letters over `ℕ`, by comparing all components. -/
instance decEqTupleLetter (k : ℕ) : DecidableEq (Fin k → Option ℕ) :=
  fun f g => if h : ∀ j, f j = g j then isTrue (funext h)
    else isFalse fun he => h fun j => congrFun he j

/-- The language of the underlying grammar, which is context-free. -/
public def hatLanguage {T : Type*} (G : CFHG T) :
    { L : Language (Fin G.k → Option T) // L.IsContextFree } :=
  ⟨G.hat.language, G.hat, rfl⟩

/-- Padding insertions of a word: the words over `Option T` obtained from `w`
by inserting padding symbols (`none`) anywhere, i.e. those that project back
to `w` when padding is erased. -/
public def padInsert {T : Type*} (w : List T) : Set (List (Option T)) :=
  { wP | wP.filterMap id = w }

/-- The word assignment of padded words `u` to the variables: the word over
the tuple alphabet of length `max_j |u_j|` whose `i`-th letter assigns to
each variable its `i`-th letter when present and padding otherwise, so
shorter words are padded with `#` at the end. -/
public def wordAssignment {T : Type*} (k : ℕ) (u : List (List (Option T))) :
    List (Fin k → Option T) :=
  let m := ((u.map List.length).max?.getD 0)
  (List.range m).map fun i =>
    fun j : Fin k => ((u[j.val]?.getD [])[i]?.getD none)

/-- Satisfaction `L ⊢_u (α, Ĝ)`: with the remaining quantifier prefix `qs`
(`true` for `∃`, `false` for `∀`) and the partial assignment `u`, the empty
prefix holds when the word assignment of `u` belongs to the language of the
underlying grammar; an existential quantifier holds when some padded word of
a word of `L` extends the assignment to a satisfying one; a universal
quantifier holds when every word of `L` has such a padded extension. -/
public def sat {T : Type*} (G : CFHG T) (L : Language T) :
    List Bool → List (List (Option T)) → Prop
  | [], u => wordAssignment G.k u ∈ (hatLanguage G).val
  | true :: qs, u => ∃ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])
  | false :: qs, u => ∀ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])

/-- A hypergrammar derives a language when the language satisfies the full
quantification condition under the empty assignment. -/
public def derives {T : Type*} (G : CFHG T) (L : Language T) : Prop :=
  sat G L (List.ofFn G.quants) []

/-- The hyperlanguage of `G`: the set of nonempty languages that `G` derives.
The empty language is excluded, since a condition beginning with `∀` holds
for it vacuously. -/
public def hyperlanguage {T : Type*} (G : CFHG T) : Hyperlanguage T :=
  { L | L.Nonempty ∧ derives G L }

/-- An `∃*`-hypergrammar: every quantifier of the condition is existential. -/
public def IsExistsStar {T : Type*} (G : CFHG T) : Prop :=
  ∀ i, G.quants i = true

/-- An encoded tuple letter: a list of `(isLetter, value)` pairs, one per
variable (`(true, a)` is the letter `a`, `(false, _)` is padding). -/
public abbrev EncTuple := List (Bool × ℕ)

/-- An encoded rule symbol: `(0, t)` is the terminal tuple `t`, and `(A + 1, [])`
is the nonterminal `A`. -/
public abbrev EncSymbol := ℕ × EncTuple

/-- An encoded rule: a left-hand-side nonterminal and a right-hand side. -/
public abbrev EncRule := ℕ × List EncSymbol

/-- An encoded hypergrammar: the quantifier prefix (`true` for `∃`), the number
of nonterminals, the start symbol, and the list of rules. The number of word
variables is the length of the quantifier prefix. -/
public abbrev EncCFHG := List Bool × ℕ × ℕ × List EncRule

/-- Decode an encoded tuple letter to an assignment, padding with `#` when the
encoding is short. -/
public def decodeTuple (k : ℕ) (t : EncTuple) : Fin k → Option ℕ :=
  fun j => match t[j.val]? with
    | some (true, a) => some a
    | _ => none

/-- Decode an encoded rule symbol to a grammar symbol. -/
public def decodeSymbol (k : ℕ) : EncSymbol → Symbol (Fin k → Option ℕ) ℕ
  | (0, t) => Symbol.terminal (decodeTuple k t)
  | (n + 1, _) => Symbol.nonterminal n

/-- Decode an encoded rule to a context-free rule. -/
public def decodeRule (k : ℕ) : EncRule → ContextFreeRule (Fin k → Option ℕ) ℕ
  | (A, rhs) => ⟨A, rhs.map (decodeSymbol k)⟩

/-- Decode an encoded hypergrammar over the alphabet `ℕ`. -/
public def decode (e : EncCFHG) : CFHG ℕ where
  k := e.1.length
  quants := fun j => (e.1[j.val]?).getD false
  hat :=
    { NT := ℕ
      initial := e.2.2.1
      rules := (e.2.2.2.map (decodeRule e.1.length)).toFinset }

/-- Well-formed encoded hypergrammars: the start symbol is in range, every rule
left-hand side is in range, every terminal tuple has one entry per variable,
and every referenced nonterminal is in range with an empty payload. -/
public def WellFormed (e : EncCFHG) : Prop :=
  e.2.2.1 < e.2.1 ∧
    ∀ r ∈ e.2.2.2,
      r.1 < e.2.1 ∧
        ∀ s ∈ r.2,
          (s.1 = 0 ∧ s.2.length = e.1.length) ∨
            (∃ A, s.1 = A + 1 ∧ A < e.2.1 ∧ s.2 = [])

open Classical in
/-- The nonemptiness problem for `∃*` context-free hypergrammars: the decision
problem accepting exactly the bitstrings that decode to a well-formed `∃*`
hypergrammar with nonempty hyperlanguage. It rejects every bitstring that does
not decode. -/
public noncomputable def cfhgNonempty :
    MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match MetaMathlibExt.BitstringEncoding.bitDecode (α := EncCFHG) x with
    | some e =>
      decide (WellFormed e ∧ IsExistsStar (decode e) ∧ (hyperlanguage (decode e)).Nonempty)
    | none => false

/-- Nonemptiness of `∃*` context-free hypergrammars is decidable in polynomial
time: the decision problem `cfhgNonempty` lies in `P`.
Source: H. Frenkel and S. Sheinvald, "Realizable and Context-Free
Hyperlanguages", in P. Ganty and D. Della Monica (eds.), Proceedings of the
13th International Symposium on Games, Automata, Logics and Formal Verification
(GandALF 2022), EPTCS 370, 2022, pp. 114-130, doi:10.4204/EPTCS.370.8
(Theorem 15; Definitions 1, 13 and 14 for the semantics; numbering of
arXiv:2209.10306v1). -/
public theorem_wanted exists_star_nonempty_in_P :
  cfhgNonempty ∈ MetaMathlibExt.ComplexityTheory.P

end Cslib.ContextFreeHypergrammarWanted
