/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SATISFIABILITY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), MAXIMUM SATISFIABILITY.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Logics.Propositional.CNF.Semantics

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

/-!
# MAXIMUM SATISFIABILITY is NP-complete

A CNF formula (clauses of any length) and a bound `K`. The question is whether some assignment
satisfies at least `K` clauses.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- **MAX-SAT instances.** A MAX-SAT instance is a triple $(n, \varphi, K)$ of a natural number $n$
(the number of variables), a CNF formula $\varphi$ and a natural number $K$ (the bound). -/
abbrev MaxSatInstance := ℕ × Cslib.Logic.LegacyPL.CNF × ℕ

/-- **Well-formed MAX-SAT instances.** A MAX-SAT instance $(n, \varphi, K)$ is well formed when
every literal $(x, b)$ in every clause of $\varphi$ has variable index $x < n$. -/
def WellFormed (i : MaxSatInstance) : Prop :=
  (∀ clause ∈ i.2.1, ∀ l ∈ clause, l.1 < i.1)

/-- **Feasible MAX-SAT instances.** A MAX-SAT instance $(n, \varphi, K)$ is feasible when there
are truth values $a_0, \dots, a_{n-1}$ such that at least $K$ of the clauses in the list $\varphi$,
counted with multiplicity, are satisfied by the assignment $v$ with $v(x) = a_x$ for $x < n$ and
$v(x) = \mathrm{false}$ for $x \ge n$. -/
def MaxSatFeasible
    (i : MaxSatInstance) : Prop :=
  ∃ assign : List Bool, assign.length = i.1 ∧
    ∃ sub : Cslib.Logic.LegacyPL.CNF, sub.Sublist i.2.1 ∧ i.2.2 ≤ sub.length ∧
      ∀ clause ∈ sub, Cslib.Logic.LegacyPL.CNFClause.Satisfies
        (fun x => assign.getD x false) clause

open Classical in
/-- **MAXIMUM SATISFIABILITY as a decision problem.** The decision problem MAXIMUM SATISFIABILITY
accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of
MAX-SAT instances, to an instance $(n, \varphi, K)$ that is well formed (every literal of
$\varphi$ has variable index less than $n$) and feasible (some assignment of truth values to the
$n$ variables satisfies at least $K$ of the clauses of $\varphi$, counted with multiplicity).
Bitstrings that do not decode, and bitstrings that decode to instances that are not well formed,
are rejected. -/
noncomputable def maxSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxSatInstance) x with
  | some i => decide (WellFormed i ∧ MaxSatFeasible i)
  | none => false

/-- **MAXIMUM SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted maxSat_mem_NP :
    maxSatDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM SATISFIABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY. -/
public theorem_wanted satDec_polyManyOneRed_maxSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxSatDec

end MetaMathlibExt.Complexity.NPComplete.MaxSat
