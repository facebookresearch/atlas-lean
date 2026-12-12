/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.KineticIndependenceGraph

open MathlibExt.Biology.Dynamics.ComplexBalanced KineticIndependence

namespace KineticIndependenceTest

-- A, D, B are 0, 1, 2. Reactions 0, 1, 2 are A → D, D → A, D → B.
private def fork : ReactionNetwork (Fin 3) (Fin 3) where
  src m i := if i = (if m = 0 then 0 else 1) then 1 else 0
  prod m i := if i = (if m = 0 then 1 else if m = 1 then 0 else 2) then 1 else 0

-- The separator cannot distinguish the two outgoing jumps by their displacements.
example : change fork 1 1 = -1 ∧ change fork 2 1 = -1 ∧
    change fork 1 0 ≠ change fork 2 0 ∧ change fork 1 2 ≠ change fork 2 2 := by decide

-- There is no A → B edge, although A and B are connected through D.
example : Parent fork 0 1 ∧ Parent fork 1 2 ∧ ¬ Parent fork 0 2 := by
  unfold Parent reactants change fork
  simp only [Set.mem_ofPred_eq]
  decide

-- An unchanged catalyst must not be lost by computing parents from negative changes only.
private def catalysis : ReactionNetwork Bool Unit where
  src _ i := if i then 0 else 1
  prod _ _ := 1

example : change catalysis () false = 0 ∧ Parent catalysis false true :=
  ⟨rfl, by decide, (), Nat.zero_lt_one, by decide⟩

end KineticIndependenceTest
