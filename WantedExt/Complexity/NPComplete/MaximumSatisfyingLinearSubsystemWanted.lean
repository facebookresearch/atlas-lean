/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SATISFYING LINEAR SUBSYSTEM is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MAXIMUM SATISFYING LINEAR SUBSYSTEM (decision version: at least `K` equations satisfied);
E. Amaldi and V. Kann, "The complexity and approximability of finding maximum feasible subsystems
of linear relations", Theoretical Computer Science 147 (1995), 181-210,
doi:10.1016/0304-3975(94)00254-G.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)

/-!
# MAXIMUM SATISFYING LINEAR SUBSYSTEM is NP-complete

INSTANCE: a system `Ax = b` of linear equations, where `A` is an integer `m × n` matrix and `b` is
an integer `m`-vector, and a positive integer `K`. QUESTION: is there a rational `n`-vector
`x ∈ ℚⁿ` that satisfies at least `K` of the `m` equations?

The instance type and the integer encoding are those of
`CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs`, reused here: the
number `n` of variables, the list of the `m` equations, each a pair `(aᵢ, bᵢ)` of the `i`-th row
of `A` (a list of `n` integers) and the right-hand side, and the bound `K`. An integer is a pair
of naturals `(positive part, negative part)` representing their difference (`intOf`). The rows are
listed with repetition, so a repeated equation counts once per occurrence, as a row of `A` does.
Numbers are encoded in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MAXIMUM SATISFYING LINEAR SUBSYSTEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted maximumSatisfyingLinearSubsystem_mem_NP :
    maximumSatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM SATISFYING LINEAR SUBSYSTEM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM SATISFYING LINEAR SUBSYSTEM;
Amaldi and Kann (1995). -/
public theorem_wanted satDec_polyManyOneRed_maximumSatisfyingLinearSubsystem :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumSatisfyingLinearSubsystemDec

end MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem
