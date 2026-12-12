/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- **Every finite-template CSP lies in NP.** Let `A` be a well-formed finite relational
template (finite signature with arities at least `1`, finite nonempty domain). Then `CSP(A)`
is in `Cslib.Complexity.NP`: a candidate homomorphism is a polynomial-size certificate,
checkable against the finitely many listed tuples.

Source: Tomás Feder and Moshe Y. Vardi, "The Computational Structure of Monotone Monadic SNP
and Constraint Satisfaction: A Study through Datalog and Group Theory", SIAM Journal on
Computing 28(1) (1998); Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the
Complexity of Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005). -/
public theorem_wanted csp_mem_NP (A : FinRelStruct) (hA : TemplateWellFormed A) :
    cspDec A ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.CSP
