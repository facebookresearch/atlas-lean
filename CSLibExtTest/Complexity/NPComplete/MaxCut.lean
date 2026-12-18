/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCut
import CSLibExt.Computability.Complexity.Preimage

/-! # MAXIMUM CUT belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.MaxCut

-- The theorem, in the form stated for the problem.
example : maxCutDec ∈ Cslib.Complexity.NP :=
  maxCut_mem_NP

-- The same membership in the class of `MetaMathlibExt.ComplexityTheory`.
example : maxCutDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  maxCut_mem_NP

-- A problem with a polynomial-time many-one reduction to MAXIMUM CUT belongs to NP.
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hr : Cslib.Complexity.PolyManyOneRed L maxCutDec) : L ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed maxCut_mem_NP hr

#print axioms maxCut_mem_NP

end
