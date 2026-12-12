/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsDefs

/-!
# INEQUIVALENCE OF SIMPLE FUNCTIONS in terms of `plus` and `p`: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusPredWanted` use, moved here
unchanged so that their proofs can import them. The module docstring of
`WantedExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusPredWanted` states the problem
and the encoding conventions that these definitions follow.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO15] INEQUIVALENCE OF
SIMPLE FUNCTIONS, p. 276 (comment: remains NP-complete even if `f` and `g` are defined only in
terms of `plus` and `p` [Lieberherr, 1977]; Garey and Johnson list [Lieberherr, 1977] as a private
communication, which was not available).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusPred

/-- An instance, as in `InequivalenceOfSimpleFunctionsDefs`: the number `|X|` of variables,
and the prefix token lists of `f` and `g`. The raw type is the parent's: any natural number with
any two lists of natural triples, which need not parse and may hold tokens of any of the
parent's operators; `WellFormed` requires the parent's well-formedness and every token to be a
variable, `p` or `plus`. -/
abbrev InequivalenceOfSimpleFunctionsPlusPredInstance :=
  InequivalenceOfSimpleFunctions.InequivalenceOfSimpleFunctionsInstance

/-- Well-formedness of an instance: the instance of INEQUIVALENCE OF SIMPLE FUNCTIONS is
well-formed, and every token of `f` and `g` is a variable, `p` or `plus`. -/
def WellFormed (i : InequivalenceOfSimpleFunctionsPlusPredInstance) : Prop :=
  InequivalenceOfSimpleFunctions.WellFormed i ∧ ∀ t ∈ i.2.1 ++ i.2.2, t.1 = 0 ∨ t.1 = 2 ∨ t.1 = 3

/-- Some assignment of non-negative integers to the variables gives `f` and `g` different
values, exactly as in `InequivalenceOfSimpleFunctionsDefs`. -/
def InequivalenceOfSimpleFunctionsPlusPredFeasible
    (i : InequivalenceOfSimpleFunctionsPlusPredInstance) : Prop :=
  InequivalenceOfSimpleFunctions.InequivalenceOfSimpleFunctionsFeasible i

open Classical in
/-- INEQUIVALENCE OF SIMPLE FUNCTIONS in terms of `plus` and `p` as a decision problem over
bitstrings. -/
noncomputable def inequivalenceOfSimpleFunctionsPlusPredDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := InequivalenceOfSimpleFunctionsPlusPredInstance) x with
  | some i => decide (WellFormed i ∧ InequivalenceOfSimpleFunctionsPlusPredFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusPred
