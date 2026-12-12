/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Lean

/-!
# Functor coherence search budget

This module registers option `functorCoherence.searchHeartbeats` which bounds the
`Lift` instance search performed by the `functor_coherence` tactic.

* Default `60000` heartbeats provides headroom for legitimate goals.
* `0` means unbounded and is not recommended: on goals that do not lift into the
  free syntax the search can hang indefinitely.
Usage is capped so exhaustion can be reported as budget exhaustion rather than a
refutation.
-/

public meta section

namespace CategoryTheory.Mathlib.Tactic.FunctorCoherence

/-- Heartbeat bound for the `Lift` instance search inside `functor_coherence`.
`0` means unbounded (not recommended). -/
register_option functorCoherence.searchHeartbeats : Nat := {
  defValue := 60000
  descr := "heartbeat bound for Lift instance search in functor_coherence (0 = unbounded, not recommended)"
}

end CategoryTheory.Mathlib.Tactic.FunctorCoherence
