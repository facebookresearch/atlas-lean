/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.GameTheory.ShapleyValue

@[expose] public section

/-! # Multicast cost sharing

A fixed rooted tree has nonnegative link costs. Finitely many receivers have locations on the
tree and nonnegative private values; they may share a location or be at the root. The cost of
service sums the costs of the links used by at least one served receiver, and net welfare
subtracts that cost from the total value of the served receivers. A direct mechanism chooses
whom to serve and charges only those served, based on reported values rather than true values.
The cost function uses the positive-cost convention for a transferable-utility game.

## References

* Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast
  Transmissions", *Journal of Computer and System Sciences* 63 (2001), pp. 21–41,
  §§2.1–2.2, pp. 24–25 (the fixed-tree model, `T(R)`, `c(T(R))`, `NW(R)`, and `R(u)`).
* Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism
  Design", Chapter 14 of *Algorithmic Game Theory*, Cambridge University Press (2007),
  §14.2.2, pp. 367–368 (net welfare and the direct mechanism).
-/

namespace MathlibExt.GameTheory.Multicast

open ShapleyValue (CoopGame)
open scoped BigOperators NNReal

/-- **Multicast cost-sharing problem.** A fixed undirected tree on `V` has a source at its
`root` and a nonnegative real cost on each link. The finite type `Receiver` indexes the users;
`receiverAt` gives their locations and `value` their nonnegative private values for service.
Receivers need not occupy distinct vertices, may be at the source, and may be absent entirely.
The vertex type itself need not be finite. This is the fixed-tree model of Feigenbaum,
Papadimitriou and Shenker, "Sharing the Cost of Multicast Transmissions", §2.1, p. 24. -/
structure MulticastInstance (V Receiver : Type*) [Finite Receiver] where
  /-- The fixed network tree, viewed as an undirected graph. -/
  tree : SimpleGraph V
  /-- The network is connected and acyclic. -/
  isTree : tree.IsTree
  /-- The source of the transmission. -/
  root : V
  /-- The cost of using a link once. -/
  linkCost : tree.edgeSet → ℝ≥0
  /-- The vertex where each receiver is located. -/
  receiverAt : Receiver → V
  /-- Each receiver's true value for receiving the transmission. -/
  value : Receiver → ℝ≥0

namespace MulticastInstance

variable {V Receiver : Type*} [Finite Receiver] (I : MulticastInstance V Receiver)

/-- **Links used for multicast service.** The finite union of the link sets of the unique
simple paths from the root of `I` to each receiver in `R`. Each shared link occurs only once;
receivers at the root contribute no links, and the union for `R = ∅` is empty. This is `T(R)`
viewed as a set of links in Feigenbaum, Papadimitriou and Shenker (2001), §2.1, p. 24. -/
noncomputable def deliveryEdges (R : Finset Receiver) : Finset I.tree.edgeSet := by
  classical
  exact R.biUnion fun j =>
    let p := (I.isTree.existsUnique_path I.root (I.receiverAt j)).exists.choose
    p.edges.toFinset.subtype (· ∈ I.tree.edgeSet)

/-- **Multicast coalition cost.** The sum `c(R)` of the nonnegative link costs on the union
of the root-to-receiver paths for `R`. It is zero for an empty coalition, and shared links
are counted once. This is `c(T(R))` in Feigenbaum, Papadimitriou and Shenker (2001), §2.1,
p. 24. -/
noncomputable def cost (R : Finset Receiver) : ℝ≥0 :=
  ∑ e ∈ I.deliveryEdges R, I.linkCost e

/-- **Net welfare of multicast service.** The sum of the true values of the receivers in
`R`, minus `c(R)` in `ℝ`, so welfare can be negative. Charges play no role and the empty
coalition has welfare zero. This is `NW(R)` in Feigenbaum, Papadimitriou and Shenker (2001),
§2.1, p. 24. -/
noncomputable def netWelfare (R : Finset Receiver) : ℝ :=
  (∑ j ∈ R, (I.value j : ℝ)) - (I.cost R : ℝ)

/-- **Multicast cost as a cooperative game.** On a finite receiver type, the characteristic
function of the game assigns every set `R` its service cost `c(R)` coerced to `ℝ`, not its
negative or its net welfare. The empty coalition has cost zero. The service cost is
`c(T(R))` in Feigenbaum, Papadimitriou and Shenker (2001), §2.1, p. 24. -/
noncomputable def costGame : CoopGame Receiver where
  charFun R := (I.cost R.toFinite.toFinset : ℝ)
  empty := by simp [cost, deliveryEdges]

end MulticastInstance

/-- **Direct multicast cost-sharing mechanism.** For each profile of nonnegative real reports
from the finite receiver type, the mechanism selects a finite set of receivers and gives each
selected receiver a nonnegative real charge. Unserved receivers have no charge, including when
no one is served. This models `R(u)` and the charges of Feigenbaum, Papadimitriou and Shenker
(2001), §2.2, p. 25, without requiring incentive, participation, efficiency or budget properties.
-/
structure Mechanism (Receiver : Type*) [Finite Receiver] where
  /-- The receivers selected at the reported values. -/
  served : (Receiver → ℝ≥0) → Finset Receiver
  /-- The charge of a selected receiver at the same reported values. -/
  charge (reports : Receiver → ℝ≥0) : ↥(served reports) → ℝ≥0

end MathlibExt.GameTheory.Multicast
