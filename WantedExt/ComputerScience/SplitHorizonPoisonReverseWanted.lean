/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Networking.DistanceVector

/-!
# Split horizon and poison reverse in distance-vector routing
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Networking.DistanceVector

open SimpleGraph

/-- A synchronous round for a fixed destination, using only the previous round's advertisements.
An estimate is masked by `⊤` precisely when the sender routes through the receiver. With no
retained advertisements, this models both split-horizon omission and poison reverse. A finite
new route chooses any adjacent neighbor attaining the minimum; infinite routes and the
destination have no next hop. Old next hops may refer to links that have just failed. -/
@[expose] public def IsSplitHorizonRound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c : V → V → ℕ) (y : V)
    (D : V → ℕ∞) (hop : V → Option V) (D' : V → ℕ∞) (hop' : V → Option V) : Prop :=
  let advertised := fun x v ↦ if hop v = some x then ⊤ else D v
  ∀ x, D' x = step G c (fun v _ ↦ advertised x v) x y ∧
    if x = y then hop' x = none else
      match hop' x with
      | none => D' x = ⊤
      | some v => G.Adj x v ∧ D' x ≠ ⊤ ∧ D' x = (c x v : ℕ∞) + advertised x v

/-- Split horizon and poison reverse in synchronous distance-vector routing. Round zero records
the routes before failure, and subsequent rounds satisfy `IsSplitHorizonRound`.

On the path `A–B–C` (vertices `0,1,2`), with costs `c(A,B)=c(B,A)=1`, `c(B,C)=2`,
initial estimates `3,2` to `C` and next hops `B,C`, deleting `B–C` makes `B` unreachable
in round one and both `A,B` unreachable in every round from round two onward.

On the unit-cost triangle `A,B,C` with the additional edge `A–Z` (vertices `0,1,2,3`),
initial estimates to `Z` are `1,2,2` and next hops are `Z,A,A`. After deleting `A–Z`,
for every round `k ≥ 3` exactly one of `A,B,C` has a finite estimate, equal to `k+1`,
whichever minimizing neighbors are chosen. Thus the finite estimates increase without bound.
The isolated destination's initial estimate and next hop are arbitrary in both examples.

Source: A. C. Snoeren, *Distance-vector Routing*, Lecture 13 of CSE 123: Computer Networks,
UC San Diego, Fall 2010, slides 13, 15 and 17; the destination on slide 17 is called `D`. -/
public theorem_wanted split_horizon_poison_reverse :
    (∀ (c : Fin 3 → Fin 3 → ℕ) (hAB : c 0 1 = 1) (hBA : c 1 0 = 1)
        (hBC : c 1 2 = 2) (D : ℕ → Fin 3 → ℕ∞) (hop : ℕ → Fin 3 → Option (Fin 3))
        (hA : D 0 0 = 3) (hB : D 0 1 = 2) (hAB₀ : hop 0 0 = some 1)
        (hBC₀ : hop 0 1 = some 2)
        (hstep : ∀ k, IsSplitHorizonRound ((pathGraph 3).deleteEdges {s(1, 2)}) c 2
          (D k) (hop k) (D (k + 1)) (hop (k + 1))),
      D 1 1 = ⊤ ∧ ∀ k, 2 ≤ k → D k 0 = ⊤ ∧ D k 1 = ⊤) ∧
    (let G : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(0, 3)}
     ∀ (c : Fin 4 → Fin 4 → ℕ) (hcost : ∀ x v, G.Adj x v → c x v = 1)
         (D : ℕ → Fin 4 → ℕ∞) (hop : ℕ → Fin 4 → Option (Fin 4))
         (hA : D 0 0 = 1) (hB : D 0 1 = 2) (hC : D 0 2 = 2)
         (hAZ : hop 0 0 = some 3) (hBA : hop 0 1 = some 0) (hCA : hop 0 2 = some 0)
         (hstep : ∀ k, IsSplitHorizonRound (G.deleteEdges {s(0, 3)}) c 3
           (D k) (hop k) (D (k + 1)) (hop (k + 1))),
       ∀ k, 3 ≤ k → (∃! x : Fin 4, x ≠ 3 ∧ D k x ≠ ⊤) ∧
         ∀ x, x ≠ 3 → D k x ≠ ⊤ → D k x = ((k + 1 : ℕ) : ℕ∞))

end Cslib.Algorithms.Networking.DistanceVector
