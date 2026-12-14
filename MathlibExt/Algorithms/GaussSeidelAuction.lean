/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algorithms.EpsilonComplementarySlackness
public import Mathlib.Logic.Relation

/-!
# Gauss-Seidel auction algorithm for the assignment problem

This module states Bertsekas's sequential auction algorithm for integer assignment costs in the
minimum-cost convention.
A state records each object's current owner and price. One step lets a single unassigned person
bid for a least reduced-cost object, raises that object's price, and replaces its previous owner.
A complete run is a finite sequence of such steps from the empty zero-price state to a complete
assignment.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 111–115.
-/

@[expose] public section

namespace AssignmentDual

/-- **State of the Gauss-Seidel auction algorithm.** `owner j` is the current owner of object `j`,
when it has one, and `price j` is its current price.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 111–115. -/
structure GaussSeidelAuctionState (n : ℕ) where
  /-- The current owner of an object, if it has one.

  Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
  Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 112–113. -/
  owner : Fin n → Option (Fin n)
  /-- The current integer price of an object.

  Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
  Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 111–113. -/
  price : Fin n → ℤ
  /-- No person owns two different objects.

  Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
  Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 112–113. -/
  owner_injective : ∀ {j k i}, owner j = some i → owner k = some i → j = k

namespace GaussSeidelAuctionState

/-- A person is unassigned when no object has that person as its current owner.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 112–115. -/
def IsUnassigned {n : ℕ} (s : GaussSeidelAuctionState n) (i : Fin n) : Prop :=
  ∀ j, s.owner j ≠ some i

/-- An auction state is complete when every person owns some object.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 112–115. -/
def IsComplete {n : ℕ} (s : GaussSeidelAuctionState n) : Prop :=
  ∀ i, ∃ j, s.owner j = some i

end GaussSeidelAuctionState

/-- The initial Gauss-Seidel auction state has every person unassigned and every object price zero.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, p. 115. -/
def initialGaussSeidelAuctionState (n : ℕ) : GaussSeidelAuctionState n where
  owner := fun _ ↦ none
  price := fun _ ↦ 0
  owner_injective := by simp

/-- **A bid in the minimum-cost Gauss-Seidel auction algorithm.** For integer costs `c`, state `s`,
person `i`, and chosen object `j`, `v` is the least reduced cost `c i k + s.price k`. If there is
one object, `w = v`; otherwise, `w` is the least reduced cost among objects other than `j`.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, bidding phase (5)–(7),
pp. 112–113, in the equivalent minimum-cost sign convention. -/
def isGaussSeidelAuctionBid {n : ℕ} (c : Fin n → Fin n → ℤ)
    (s : GaussSeidelAuctionState n) (i j : Fin n) (v w : ℤ) : Prop :=
  v = rowPotential c s.price i ∧ v = c i j + s.price j ∧
    ((n = 1 ∧ w = v) ∨
      (n ≠ 1 ∧ ∃ k, k ≠ j ∧ w = c i k + s.price k ∧
        ∀ l, l ≠ j → w ≤ c i l + s.price l))

/-- **One Gauss-Seidel auction step.** A single unassigned person bids for a least reduced-cost
object. Its new price is the second least reduced cost minus the unpriced cost plus `ε`; the object
is assigned to the bidder, replacing its previous owner.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, bidding and assignment phases,
pp. 112–113, and the Gauss-Seidel variant, p. 115, in the equivalent minimum-cost sign convention. -/
def gaussSeidelAuctionStep {n : ℕ} (c : Fin n → Fin n → ℤ) (ε : ℤ)
    (s t : GaussSeidelAuctionState n) : Prop :=
  ∃ i j v w, s.IsUnassigned i ∧ isGaussSeidelAuctionBid c s i j v w ∧
    t.owner = Function.update s.owner j (some i) ∧
    t.price = Function.update s.price j (w - c i j + ε)

/-- **Bertsekas's Gauss-Seidel auction algorithm.** For integer costs and `ε > 0`, a completed run
is a state reachable from the empty zero-price state by finitely many Gauss-Seidel auction steps
and in which every person is assigned.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §2, pp. 112–115. -/
def gaussSeidelAuction {n : ℕ} (c : Fin n → Fin n → ℤ) (ε : ℤ)
    (final : GaussSeidelAuctionState n) : Prop :=
  0 < ε ∧
    Relation.ReflTransGen (gaussSeidelAuctionStep c ε) (initialGaussSeidelAuctionState n) final ∧
    final.IsComplete

/-- **Scaled Gauss-Seidel auction algorithm.** Multiply every cost by `n + 1` and run the
Gauss-Seidel auction algorithm with `ε = 1`.

Source: D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation Method for the
Assignment Problem*, Annals of Operations Research 14 (1988), §3, cost scaling, p. 117. -/
def scaledGaussSeidelAuction {n : ℕ} (c : Fin n → Fin n → ℤ)
    (final : GaussSeidelAuctionState n) : Prop :=
  gaussSeidelAuction (fun i j ↦ ((n + 1 : ℕ) : ℤ) * c i j) 1 final

end AssignmentDual
