/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FINITE STATE AUTOMATON INEQUIVALENCE for finite languages is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AL1] FINITE STATE AUTOMATON
INEQUIVALENCE, p. 265, comment: the general problem is NP-complete "if `A₁` and `A₂` both
recognize finite languages (a property that can be checked in polynomial time)" (no separate
citation; the related [AL9] comment, p. 267, records that REGULAR EXPRESSION INEQUIVALENCE is
NP-complete for star-free expressions, which denote finite languages, citing L. J. Stockmeyer
and A. R. Meyer, "Word problems requiring exponential time (preliminary report)", STOC 1973,
1-9, doi:10.1145/800125.804029).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Finite.Defs
public import WantedExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnaryWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceFinite

open MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnary

/-!
# FINITE STATE AUTOMATON INEQUIVALENCE for finite languages is NP-complete

INSTANCE: two nondeterministic finite state automata `A₁` and `A₂` having the same input
alphabet `Σ` (an automaton `A = (Q, Σ, δ, q₀, F)` consists of a finite set `Q` of states, the
input alphabet `Σ`, a transition function `δ` mapping `Q × Σ` into subsets of `Q`, an initial
state `q₀`, and a set `F ⊆ Q` of accept states), where `A₁` and `A₂` both recognize finite
languages (the comment's restriction). QUESTION: do `A₁` and `A₂` recognize different
languages?

Automata are encoded as in `FiniteStateAutomatonInequivalenceUnaryWanted`
(`FiniteStateAutomatonInequivalenceUnary.AutomatonData`: the number `n` of states, the initial
state, the accept states and the transitions `((s, a), t)`), over the alphabet
`Σ = {0, …, m - 1}` of any size `m`. An automaton recognizes the language of the CSLibExt
`Cslib.Automata.EncodedNFA` it denotes
(`FiniteStateAutomatonInequivalenceUnary.toEncodedNFA`: start state `q₀`, no ε-moves), i.e.,
of the Mathlib `εNFA`. `WellFormed` requires both languages to be finite (`Set.Finite`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: both automata are well-formed over the alphabet
`{0, …, m - 1}`, and both recognize finite languages. -/
def WellFormed (i : AutomatonInequivalenceInstance) : Prop :=
  AutomatonWellFormed i.1 i.2.1 ∧ AutomatonWellFormed i.1 i.2.2 ∧
    Set.Finite (toEncodedNFA i.2.1).language ∧ Set.Finite (toEncodedNFA i.2.2).language

open Classical in
/-- FINITE STATE AUTOMATON INEQUIVALENCE for finite languages as a decision problem over
bitstrings. -/
noncomputable def automatonInequivalenceFiniteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := AutomatonInequivalenceInstance) x with
  | some i => decide (WellFormed i ∧ AutomatonInequivalenceFeasible i)
  | none => false

/-- **FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite languages belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted automatonInequivalenceFinite_mem_NP :
    automatonInequivalenceFiniteDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FINITE STATE AUTOMATON INEQUIVALENCE for automata recognizing finite
languages.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AL1], comment. -/
public theorem_wanted satDec_polyManyOneRed_automatonInequivalenceFinite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec automatonInequivalenceFiniteDec

end MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceFinite
