/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATCHING FOR FINITELY PRESENTED ALGEBRAS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN17] UNIFICATION FOR FINITELY
PRESENTED ALGEBRAS, p. 253 (comment: "Remains NP-complete if only one of e and f contains
variable symbols, but is solvable in polynomial time if neither contains variable symbols.");
D. Kozen, "Complexity of finitely presented algebras", Proceedings of the 9th
Annual ACM Symposium on Theory of Computing (STOC 1977), 164-177,
doi:10.1145/800105.803406.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebrasWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras

open MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras
  (UnificationForFinitelyPresentedAlgebrasInstance UnificationForFinitelyPresentedAlgebrasFeasible)

/-!
# MATCHING FOR FINITELY PRESENTED ALGEBRAS is NP-complete

UNIFICATION FOR FINITELY PRESENTED ALGEBRAS ([AN17],
`UnificationForFinitelyPresentedAlgebrasWanted`) restricted to instances in which only one of
the two expressions `e` and `f` contains variable symbols. INSTANCE: a finite presentation of an
algebra `A` (generators `G`, operators `O` of various finite dimensions, defining relations `Γ`),
a variable set `V`, and two well-formed expressions `e` and `f` over `G`, `O` and `V`, exactly
one of which contains a variable symbol. QUESTION: is there an assignment to each `v ∈ V` of a
unique term `I(v)` over `G` and `O` such that `I(e)` and `I(f)` represent the same element of
`A`?

The instance, the term encoding and the question are those of
`UnificationForFinitelyPresentedAlgebrasWanted`; only the restriction is new, in `WellFormed`.
In the token lists of the instance a variable symbol is a token `(0, v)` (`HasVariable`), and
"only one of `e` and `f`" is read as exactly one; the comment treats the case where neither
expression contains a variable separately (solvable in polynomial time).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- A token list contains a variable symbol: some token `(0, v)`. -/
def HasVariable (l : List (ℕ × ℕ)) : Prop :=
  ∃ t ∈ l, t.1 = 0

/-- Well-formedness of an instance: the [AN17] well-formedness, and exactly one of the two
expressions `e`, `f` contains a variable symbol. -/
def WellFormed (i : UnificationForFinitelyPresentedAlgebrasInstance) : Prop :=
  UnificationForFinitelyPresentedAlgebras.WellFormed i ∧
    (HasVariable i.2.2.2.2.1 ∧ ¬ HasVariable i.2.2.2.2.2 ∨
      HasVariable i.2.2.2.2.2 ∧ ¬ HasVariable i.2.2.2.2.1)

open Classical in
/-- MATCHING FOR FINITELY PRESENTED ALGEBRAS as a decision problem over bitstrings. -/
noncomputable def matchingForFinitelyPresentedAlgebrasDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnificationForFinitelyPresentedAlgebrasInstance) x with
  | some i => decide (WellFormed i ∧ UnificationForFinitelyPresentedAlgebrasFeasible i)
  | none => false

/-- **MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted matchingForFinitelyPresentedAlgebras_mem_NP :
    matchingForFinitelyPresentedAlgebrasDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MATCHING FOR FINITELY PRESENTED ALGEBRAS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN17], comment; Kozen (1977). -/
public theorem_wanted satDec_polyManyOneRed_matchingForFinitelyPresentedAlgebras :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matchingForFinitelyPresentedAlgebrasDec

end MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras
