/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

@[expose] public section

namespace MathlibExt.Logic.MutualDefaultNegationWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open Cslib.Algorithms.SAT.Horn (close)

/-- The program `p ← not q`, `q ← not p`, with `p` encoded as `0` and `q` as `1`. -/
def program : StableModelExistenceInstance := [(0, [], [1]), (1, [], [0])]

/-- Mutual default negation has exactly the stable models `{p}` and `{q}`. Each singleton's
reduct consists only of its own positive fact and has that singleton as its least model.
The empty candidate's reduct consists of both facts and has least model `{p, q}`; the full
candidate's reduct has no rules and has the empty least model. Here `p = 0` and `q = 1`.

Sources: M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming",
ICLP/SLP 1988, MIT Press, pp. 1070–1080, Sections 2–3,
https://www.cs.utexas.edu/~vl/papers/stable.ps;
V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
Principles of Knowledge Representation, CSLI Publications, 1996, pp. 69–127,
Sections 3.1 and 3.8, https://www.cs.utexas.edu/~vl/papers/flp.ps. -/
public theorem_wanted stableModels_eq_singletons :
    (∀ M : Finset ℕ, IsStableModel program M ↔ M = {0} ∨ M = {1}) ∧
    reduct program {0} = [[(0, true)]] ∧
    close (reduct program {0}) ∅ = {0} ∧
    reduct program {1} = [[(1, true)]] ∧
    close (reduct program {1}) ∅ = {1} ∧
    reduct program ∅ = [[(0, true)], [(1, true)]] ∧
    close (reduct program ∅) ∅ = {0, 1} ∧
    reduct program {0, 1} = [] ∧
    close (reduct program {0, 1}) ∅ = ∅

end MathlibExt.Logic.MutualDefaultNegationWanted
