/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FIRST ORDER SUBSUMPTION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [LO18] FIRST ORDER SUBSUMPTION (reference:
[Baxter, 1976], [Baxter, 1977]; transformation from 3SAT), p. 264;
L. D. Baxter, *The Complexity of Unification*, Doctoral Thesis, Department of Computer Science,
University of Waterloo (1976);
L. D. Baxter, "The NP-completeness of subsumption", unpublished manuscript (1977).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebrasWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirstOrderSubsumption

open FirstOrder FirstOrder.Language
open MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras (lang tokens)

/-!
# FIRST ORDER SUBSUMPTION is NP-complete

INSTANCE: a finite set `U` of "variable symbols", a finite set `C` of "function symbols", a
collection `E = {E₁, E₂, ..., Eₘ}` of expressions over `U ∪ C`, and a collection
`F = {F₁, F₂, ..., Fₙ}` of expressions over `C`.
QUESTION: is there a substitution mapping `s` that assigns to each `u ∈ U` an expression `s(u)`
over `C` such that, if `s(Eᵢ)` denotes the result of substituting for each occurrence in `Eᵢ` of
each `u ∈ U` the corresponding expression `s(u)`, then `{s(E₁), s(E₂), ..., s(Eₘ)}` is a subset of
`{F₁, F₂, ..., Fₙ}`?

Expressions are first-order terms. The function symbols of `C` are `0, …, |C| - 1`, each with
its arity (constants have arity `0`), as in
`UnificationForFinitelyPresentedAlgebrasWanted`: `lang ar` is the first-order language whose
function symbols are the indices of the arity list `ar`. Expressions over `U ∪ C` are Mathlib's
terms `(lang ar).Term (Fin |U|)`, with variables `0, …, |U| - 1`; expressions over `C` are the
closed terms `(lang ar).Term Empty`; `s(Eᵢ)` is `Term.subst`.

Expressions are given by the prefix token lists `tokens` of that module (Mathlib's
`Term.listEncode`): `(0, u)` is the variable `u` and `(1, f)` the function symbol `f`, followed
by the tokens of its arguments. Since the arities are part of the instance, a token list
determines the expression.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the arities of the function symbols of `C`, the number `|U|` of variables, the
token lists of `E₁, ..., Eₘ` and the token lists of `F₁, ..., Fₙ`. -/
abbrev FirstOrderSubsumptionInstance :=
  List ℕ × ℕ × List (List (ℕ × ℕ)) × List (List (ℕ × ℕ))

/-- The expressions `E₁, ..., Eₘ` over `U ∪ C` whose token lists are those of the instance. -/
def Patterns (i : FirstOrderSubsumptionInstance) (es : List ((lang i.1).Term (Fin i.2.1))) :
    Prop :=
  es.map (tokens Fin.val) = i.2.2.1

/-- The expressions `F₁, ..., Fₙ` over `C` whose token lists are those of the instance. -/
def Targets (i : FirstOrderSubsumptionInstance) (fs : List ((lang i.1).Term Empty)) : Prop :=
  fs.map (tokens Empty.elim) = i.2.2.2

/-- Well-formedness of an instance: the token lists of `E` are those of expressions over `U ∪ C`
and the token lists of `F` are those of expressions over `C`. -/
def WellFormed (i : FirstOrderSubsumptionInstance) : Prop :=
  (∃ es, Patterns i es) ∧ ∃ fs, Targets i fs

/-- Some substitution `s` of expressions over `C` for the variables maps every `Eᵢ` to one of the
`Fⱼ`. -/
def FirstOrderSubsumptionFeasible (i : FirstOrderSubsumptionInstance) : Prop :=
  ∃ es, Patterns i es ∧ ∃ fs, Targets i fs ∧
    ∃ s : Fin i.2.1 → (lang i.1).Term Empty, ∀ e ∈ es, e.subst s ∈ fs

open Classical in
/-- FIRST ORDER SUBSUMPTION as a decision problem over bitstrings. -/
noncomputable def firstOrderSubsumptionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FirstOrderSubsumptionInstance) x with
  | some i => decide (WellFormed i ∧ FirstOrderSubsumptionFeasible i)
  | none => false

/-- **FIRST ORDER SUBSUMPTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted firstOrderSubsumption_mem_NP :
    firstOrderSubsumptionDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to FIRST ORDER SUBSUMPTION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO18]; Baxter (1976, 1977). -/
public theorem_wanted sat3Dec_polyManyOneRed_firstOrderSubsumption :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec firstOrderSubsumptionDec

end MetaMathlibExt.Complexity.NPComplete.FirstOrderSubsumption
