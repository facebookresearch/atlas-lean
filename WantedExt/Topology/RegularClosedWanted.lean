/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.RegularClosedFrame

/-!
# The Boolean algebra of regular closed sets (wanted)

The regular closed subsets of a topological space form a Boolean algebra under inclusion, with
union as join, the closure of the interior of the intersection as meet, and the closure of the
complement as complement.
-/

@[expose] public section

namespace Topology.RegularClosedWanted

open Topology.RegularClosed

/-- **The regular closed sets form a Boolean algebra.** For a topological space `T`, the type of
regular closed subsets of `T` carries a Boolean algebra whose order is inclusion and whose
operations are `X ⊔ Y = X ∪ Y`, `X ⊓ Y = closure (interior (X ∩ Y))`, `Xᶜ = closure Xᶜ`,
`⊥ = ∅` and `⊤ = T`.

Source: [R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, *Topological logics
with connectedness over Euclidean spaces* (Section 2.1, p. A:7)][kontchakov2013topological]. -/
public theorem_wanted exists_booleanAlgebra_regularClosed (T : Type*) [TopologicalSpace T] :
    ∃ _ : BooleanAlgebra {X : Set T // IsRegularClosed X},
      (∀ X Y : {X : Set T // IsRegularClosed X}, X ≤ Y ↔ X.1 ⊆ Y.1) ∧
      (∀ X Y : {X : Set T // IsRegularClosed X}, (X ⊔ Y).1 = X.1 ∪ Y.1) ∧
      (∀ X Y : {X : Set T // IsRegularClosed X}, (X ⊓ Y).1 = rcInf X.1 Y.1) ∧
      (∀ X : {X : Set T // IsRegularClosed X}, Xᶜ.1 = rcCompl X.1) ∧
      (⊥ : {X : Set T // IsRegularClosed X}).1 = ∅ ∧
      (⊤ : {X : Set T // IsRegularClosed X}).1 = Set.univ

end Topology.RegularClosedWanted
