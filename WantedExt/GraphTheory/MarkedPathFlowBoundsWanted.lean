/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MarkedPathFlow

/-!
# Sharp bounds for paths meeting marked arcs

Deleting the marked labels leaves precisely the paths that avoid them. Redirecting their
heads to a fresh sink records the prefix of each marked path up to and including its first
marked arc. These are different networks: in the second, the old sink is an ordinary vertex.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

/-- **Range of marked path weight.** In a finite directed acyclic network let `s` have no
incoming arc and `t` no outgoing arc, with `s ≠ t`. Fix nonnegative real loads conserved
at every other vertex. Over all path decompositions of these loads the attainable weight
of paths meeting a given set of arc labels is a nonempty closed interval. Its lower endpoint
is the source outflow minus the maximum flow with the marked arcs deleted. Its upper endpoint
is the maximum flow after redirecting their heads to a fresh sink. Both networks use the
original capacities on their surviving labels, including parallel labels.

Source: H. Zheng, C. Ma and C. Kingsford (2022), §2.4.1, Theorem 1,
<https://doi.org/10.1089/cmb.2021.0444>. -/
theorem_wanted attainableMarkedWeights_bounds
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (s t : V) (hst : s ≠ t)
    (hs : ∀ e, head e ≠ s) (ht : ∀ e, tail e ≠ t)
    (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    let lo := -((incidenceMatrix tail head).mulVec x s) - maximumAvoidingFlow tail head x s t M
    let hi := maximumFirstHitFlow tail head x s M
    lo ≤ hi ∧ attainableMarkedWeights tail head s t x M = Set.Icc lo hi

end MathlibExt.Combinatorics.Graph.ArcNetwork
