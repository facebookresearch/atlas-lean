/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics
public import WantedExt.Logic.SupportedModelsWanted

/-! # Supported models as fixed points -/

@[expose] public section

namespace MathlibExt.Logic.SupportedModelsFixedPointsWanted

open Cslib.LogicProgramming
open MathlibExt.Logic.SupportedModelsWanted

/-- An interpretation `I` is supported by a finite ground normal program `P` if and only if
`I ⊆ T_P(I)`, and `I` is a supported model of `P` if and only if `T_P(I) = I`: the supported
models of `P` are exactly the fixed points of its immediate-consequence operator.

Sources: P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
2004/05, Proposition 2.19 and its proof,
https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf. -/
public theorem_wanted supportedModels_fixedPoints {α : Type*} (P : NormalProgram α) (I : Set α) :
    (IsSupported P I ↔ I ⊆ P.immediateConsequence I) ∧
    (IsSupportedModel P I ↔ P.immediateConsequence I = I)

end MathlibExt.Logic.SupportedModelsFixedPointsWanted
