/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term: definitions

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2],
p. 251, comment: "Remains NP-complete even if none of the polynomials has a term involving more
than two variables", credited there to L. G. Valiant (1977, private communication; not
available).
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.QuadraticEquationsOverGF2Wanted` uses, moved here from that module
so that its proof can import them from `CSLibExt`.

INSTANCE: polynomials `P₁, …, Pₘ` over `GF[2]` in the variables `x₁, …, xₙ`, each a sum of terms,
each term either `1` or a product of distinct variables, and no term involving more than two
variables. QUESTION: is there `(u₁, …, uₙ) ∈ {0, 1}ⁿ` with `Pᵢ(u₁, …, uₙ) = 0` for
`1 ≤ i ≤ m`?

This is the restriction of [AN9] ALGEBRAIC EQUATIONS OVER GF[2]
(`WantedExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Wanted`) recorded in Garey and
Johnson's comment. The instance, its well-formedness and the question are those of the parent:
a term is the list of the indices of its variables (`[]` is the term `1`), with distinct indices
below `n`, so the number of variables of a term is the length of its list. The restriction adds
that every term has at most two variables. Garey and Johnson add that the problem is solvable in
polynomial time if no term involves more than one variable.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2],
p. 251, comment: "Remains NP-complete even if none of the polynomials has a term involving more
than two variables", credited there to L. G. Valiant (1977, private communication; not
available).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

/-- Well-formedness of an instance: a well-formed ALGEBRAIC EQUATIONS OVER GF[2] instance in
which no term involves more than two variables. -/
def WellFormed (i : AlgebraicEquationsOverGF2Instance) : Prop :=
  AlgebraicEquationsOverGF2.WellFormed i ∧ ∀ P ∈ i.2, ∀ t ∈ P, t.length ≤ 2

open Classical in
/-- ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term as a decision problem
over bitstrings. -/
noncomputable def quadraticEquationsOverGF2Dec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := AlgebraicEquationsOverGF2Instance) x with
  | some i => decide (WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
