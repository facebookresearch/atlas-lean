/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), 1|prec|sum w_j C_j; E. L.
Lawler, "Sequencing jobs to minimize total weighted completion time subject to precedence
constraints", Annals of Discrete Mathematics 2 (1978), 75-90; J. K. Lenstra and A. H. G.
Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26
(1978), 22-35.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

/-!
# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE is NP-complete

Jobs with processing times and weights, precedence constraints, and a bound `K`. The question
is whether some ordering respecting the precedence constraints has weighted sum of completion
times at most `K`, computed by a fold over the ordering.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted precedenceWeightedCompletion_mem_NP :
    precedenceWeightedCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 1|prec|sum w_j C_j; E. L. Lawler, "Sequencing jobs to minimize total
weighted completion time subject to precedence constraints", Annals of Discrete Mathematics 2
(1978), 75-90; J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35. -/
public theorem_wanted satDec_polyManyOneRed_precedenceWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceWeightedCompletionDec

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
