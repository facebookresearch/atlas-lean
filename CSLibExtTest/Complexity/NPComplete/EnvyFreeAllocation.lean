/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SAT reduces to envy-free allocation: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

-- The reduction, in the form stated for the problem.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec envyFreeAllocationDec :=
  satDec_polyManyOneRed_envyFreeAllocation

-- With the Cook-Levin theorem, every NP language reduces to the problem.
example (L : Cslib.Complexity.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L envyFreeAllocationDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL)
    satDec_polyManyOneRed_envyFreeAllocation

#print axioms satDec_polyManyOneRed_envyFreeAllocation

end
