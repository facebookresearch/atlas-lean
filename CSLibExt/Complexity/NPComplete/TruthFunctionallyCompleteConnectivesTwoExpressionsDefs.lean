/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.TruthFunctionallyCompleteConnectivesDefs

/-!
# TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with two expressions: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.TruthFunctionallyCompleteConnectivesTwoExpressionsWanted` uses,
moved here from that module so that its proof can import them from `CSLibExt`.

INSTANCE: a set `U` of variables and a collection `C` of two well-formed Boolean expressions
over `U` (the comment's restriction `|C| = 2`). QUESTION: is `C` truth-functionally complete,
i.e., is there a truth-functionally complete set of logical connectives (unary and binary
operators) `D = {θ₁, …, θₖ}` such that for each `θᵢ ∈ D` there is an expression `E ∈ C` and a
substitution `s : U → {a, b}` for which `s(E) ≡ a θᵢ b` or `s(E) ≡ θᵢ a`?

This is the restriction of `TruthFunctionallyCompleteConnectivesDefs` to collections of two
expressions: the instance, the expressions, the substitutions and the question are that
module's, and `WellFormed` adds that `C` consists of two distinct expressions: a list of two
token lists whose parsed expressions differ. Distinct token lists are not enough, because the
reader ignores the second component of operator tokens: two encodings of one expression that
differ only there (for example two spellings of NAND whose negation tokens differ) are one
expression, and such a pair is malformed.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO10] TRUTH-FUNCTIONALLY COMPLETE
CONNECTIVES, p. 261, comment: remains NP-complete even if `|C| = 2` (reference: R. Statman
(1976), private communication).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruthFunctionallyCompleteConnectivesTwoExpressions

open MetaMathlibExt.Complexity.NPComplete.TruthFunctionallyCompleteConnectives

/-- Well-formedness of an instance: the general problem's well-formedness (every member of `C`
is an expression over `u₀, …, u_{n-1}`), and `C` consists of two distinct expressions: two
token lists whose parsed expressions differ, so two encodings of one expression count once. -/
def WellFormed (i : TruthFunctionallyCompleteConnectivesInstance) : Prop :=
  TruthFunctionallyCompleteConnectives.WellFormed i ∧ (i.2.map NonTautology.parse).Nodup ∧
    i.2.length = 2

open Classical in
/-- TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2`, as a decision problem over
bitstrings. -/
noncomputable def twoExpressionsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TruthFunctionallyCompleteConnectivesInstance) x with
  | some i => decide (WellFormed i ∧ TruthFunctionallyCompleteConnectivesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TruthFunctionallyCompleteConnectivesTwoExpressions
