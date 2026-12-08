/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.LTS

/-- **Safety by inductive invariants.** For a labelled transition system `lts`, initial states
`initial`, and bad states `bad`, `reachable` consists of states reachable from an initial state
by a finite execution, including the empty execution. A set satisfies `isInductive` if it
contains `initial` and is closed under every transition, for every label. Every inductive set
is an invariant, and `reachable` is the least inductive set under inclusion, including being
inductive itself. No bad state is reachable if and only if an inductive set disjoint from `bad`
exists. No finiteness or nonemptiness assumptions are needed.

Source: A. R. Bradley, *SAT-Based Model Checking Without Unrolling*, VMCAI 2011,
LNCS 6538, Springer, §§2–3. -/
theorem_wanted safety_by_inductive_invariants
    {State Label : Type*} (lts : LTS State Label) (initial bad : Set State) :
    let reachable : Set State := {t | ∃ s ∈ initial, lts.CanReach s t}
    let isInductive : Set State → Prop := fun J => initial ⊆ J ∧ lts.TrInv (· ∈ J)
    (∀ (J : Set State), isInductive J → reachable ⊆ J) ∧
      IsLeast {J : Set State | isInductive J} reachable ∧
      (Disjoint reachable bad ↔
        ∃ (J : Set State), isInductive J ∧ Disjoint J bad)

end Cslib.LTS
