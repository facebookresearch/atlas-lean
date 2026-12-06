/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open Cslib.Algorithms.SAT.Horn (close)

/-- Over the singleton atom set `{p}`, the normal program with its only rule
`p ← not p` has no stable model. The empty candidate has the fact reduct with
least model `{p}`; the candidate `{p}` has the empty reduct with empty least model.
Thus neither candidate is the least model of its own reduct.

Sources: M. Gelfond and V. Lifschitz, "The stable model semantics for logic
programming" (1988), §§2–3, https://www.cs.utexas.edu/~vl/papers/stable.ps;
V. Lifschitz, "Foundations of logic programming" (1996), §§3.1, 3.8,
https://www.cs.utexas.edu/~vl/papers/flp.ps. -/
public theorem_wanted selfNegation_no_stableModel (p : ℕ) :
    let P : StableModelExistenceInstance := [(p, [], [p])]
    (∀ M : Finset ℕ, ¬ IsStableModel P M) ∧
      reduct P ∅ = [[(p, true)]] ∧
      close (reduct P ∅) ∅ = {p} ∧
      reduct P {p} = [] ∧
      close (reduct P {p}) ∅ = ∅

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
