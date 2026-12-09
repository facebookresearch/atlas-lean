/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import Mathlib.Order.Antichain

@[expose] public section

namespace MetaMathlibExt.Logic.StableModelsIncomparableWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- Stable models of a finite ground normal logic program form an antichain under inclusion:
if `X` and `Y` are stable models and `X ⊆ Y`, then `X = Y`.

Here `P : StableModelExistenceInstance` encodes the finite program as a list of rules over
natural-number atoms, and interpretations are finite sets of atoms. Stability uses the existing
least-model semantics of the Gelfond–Lifschitz reduct.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, Proposition 3.1;
P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
winter semester 2004/05, Theorem 2.25(i). -/
public theorem_wanted isAntichain_stableModels (P : StableModelExistenceInstance) :
    IsAntichain (fun X Y : Finset ℕ => X ⊆ Y) {M : Finset ℕ | IsStableModel P M}

end MetaMathlibExt.Logic.StableModelsIncomparableWanted
