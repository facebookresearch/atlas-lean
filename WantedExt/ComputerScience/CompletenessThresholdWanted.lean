/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.CTL.BoundedReachability
public import CSLibExt.Logics.KripkeStructure

public section

namespace Cslib.CTL

/-- **Diameter completeness threshold for bounded existential reachability.** In a finite
Kripke structure, an atomic target is reachable from some initial state if and only if a
bounded instance of some length at most the transition system's diameter has a witness.
Consequently, failure at every such length excludes any reachable state satisfying the target.
The diameter is the least bound for shortening every path of `d + 1` transitions to at most
`d` transitions with the same endpoints. Length zero is included; no totality is required.

Source: A. Biere, A. Cimatti, E. Clarke and Y. Zhu, "Symbolic model checking without BDDs",
TACAS 1999, LNCS 1579, Definition 19 and Theorem 20. -/
theorem_wanted bounded_model_checking_complete {State Atom : Type*} [Finite State]
    (M : KripkeStructure State Atom) (p : Atom) :
    ((∃ s ∈ M.initial, Satisfies M.lts M.label s (Formula.atom p).existsFinally) ↔
      ∃ k ≤ M.lts.diameter, existsFinallyAtLength M.lts M.label M.initial (Formula.atom p) k) ∧
    ((∀ k ≤ M.lts.diameter,
        ¬ existsFinallyAtLength M.lts M.label M.initial (Formula.atom p) k) →
      ∀ s ∈ M.initial, ∀ t, M.lts.CanReach s t → ¬ M.label t p)

end Cslib.CTL
