/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Projection games (Label Cover) with indexed vertices

A projection game has left vertices `0, …, nU - 1` carrying labels in `Fin LA`, right vertices
`0, …, nV - 1` carrying labels in `Fin LB`, and a list of edges `(u, v, π)` with a projection
`π : Fin LA → Fin LB`, the uniform distribution on the list being the game's edge distribution.
An edge passes under labelings `σ` and `τ` when `π (σ u) = τ v`.

We define the product of two games (vertex pairs and label pairs, coordinatewise
projections), its powers, and the padding game whose product with a game enlarges the
left alphabet without changing the projections' behaviour.

This encoding is separate from `Cslib.Complexity.PCP.TwoProverGame`, which has abstract finite
question and answer types, an arbitrary question law and a Boolean referee. The reduction needs a
game that is itself the output of a polynomial-time map on bitstrings: vertices are numbers below
`nU` and `nV`, labels are `Fin LA` and `Fin LB` with sizes that grow under products and powers, the
question law is the uniform law on an explicit edge list (so it is a list of data, with
multiplicities), and every constraint is a projection `Fin LA → Fin LB`, the special form that the
long-code test and the parallel-repetition bound for projection games use.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §3 (the basic two-prover protocol, its `u`-parallel version and the corresponding PCP);
I. Dinur and D. Steurer, "Analytical approach to parallel repetition", arXiv:1305.1979v3 (2014;
STOC 2014), §2.1-2.2 (projection games and playing them in parallel).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

/-- **Indexed projection game.** Left vertices are the numbers below `nU`, labeled in `Fin LA`;
right vertices are the numbers below `nV`, labeled in `Fin LB`. Each edge `(u, v, π)` names a left
vertex `u`, a right vertex `v` and a projection `π : Fin LA → Fin LB`; the game picks an edge
uniformly from the list `edges` (repetitions allowed). -/
structure IGame where
  /-- Number of left vertices. -/
  nU : ℕ
  /-- Number of right vertices. -/
  nV : ℕ
  /-- Size of the left label set. -/
  LA : ℕ
  /-- Size of the right label set. -/
  LB : ℕ
  /-- The edges `(u, v, π)`, picked uniformly from the list. -/
  edges : List (ℕ × ℕ × (Fin LA → Fin LB))

namespace IGame

/-- **Well-formed projection game.** Every edge `(u, v, π)` has `u < nU` and `v < nV`. -/
def WellFormed (G : IGame) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.nU ∧ e.2.1 < G.nV

/-- **Passing edge.** Under a left labeling `σ` and a right labeling `τ`, the edge `(u, v, π)`
passes when `π (σ u) = τ v`. -/
def passes (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB)
    (e : ℕ × ℕ × (Fin G.LA → Fin G.LB)) : Bool :=
  decide (e.2.2 (σ e.1) = τ e.2.1)

/-- **Number of passing edges.** The number of edges of `G`, counted with multiplicity, that
pass under `σ` and `τ`. -/
def passCount (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) : ℕ :=
  (G.edges.filter (G.passes σ τ)).length

/-- **Satisfiable projection game.** Some labelings `σ` and `τ` make every edge pass. -/
def Satisfiable (G : IGame) : Prop :=
  ∃ (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB), ∀ e ∈ G.edges, G.passes σ τ e = true

/-- **Value at most `η`.** Every pair of labelings `σ`, `τ` makes at most an `η` fraction of the
edges pass: the number of passing edges is at most `η` times the number of edges. -/
def ValueAtMost (G : IGame) (η : ℝ) : Prop :=
  ∀ (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB), (G.passCount σ τ : ℝ) ≤ η * G.edges.length

/-- **Product projection.** For `π : Fin LA → Fin LB` and `π' : Fin LA' → Fin LB'`, the map on
`Fin (LA * LA')` that decodes a label as a pair `(a, a')` by `finProdFinEquiv`, applies `π` and `π'`
coordinatewise, and encodes the result as an element of `Fin (LB * LB')`. -/
def prodProj {LA LB LA' LB' : ℕ} (π : Fin LA → Fin LB) (π' : Fin LA' → Fin LB') :
    Fin (LA * LA') → Fin (LB * LB') :=
  fun a => finProdFinEquiv (π (finProdFinEquiv.symm a).1, π' (finProdFinEquiv.symm a).2)

/-- **Product of projection games.** The left vertices of `G.prod H` are the pairs `(u, u')`,
encoded as `u' + H.nU * u`, labeled in `Fin (G.LA * H.LA)`; right vertices are encoded likewise.
Its edges are all pairs of an edge `(u, v, π)` of `G` and an edge `(u', v', π')` of `H`, giving
the edge `(u' + H.nU * u, v' + H.nV * v, prodProj π π')`; the uniform distribution on them is the
product distribution. -/
def prod (G H : IGame) : IGame where
  nU := G.nU * H.nU
  nV := G.nV * H.nV
  LA := G.LA * H.LA
  LB := G.LB * H.LB
  edges := G.edges.flatMap fun e => H.edges.map fun f =>
    (f.1 + H.nU * e.1, f.2.1 + H.nV * e.2.1, prodProj e.2.2 f.2.2)

/-- **The trivial game.** One left vertex, one right vertex, one label on each side and one edge
`(0, 0, id)`; it is the unit of the product. -/
def unit : IGame where
  nU := 1
  nV := 1
  LA := 1
  LB := 1
  edges := [(0, 0, id)]

/-- **Powers of a projection game.** `G.pow 0` is the trivial game and
`G.pow (k + 1) = G.prod (G.pow k)`: the `k`-fold parallel repetition of `G`. -/
def pow (G : IGame) : ℕ → IGame
  | 0 => unit
  | k + 1 => G.prod (G.pow k)

/-- **Padding game.** One left vertex with `M` labels, one right vertex with one label, and one
edge `(0, 0, fun _ => 0)`. Its product with a game multiplies the left alphabet by `M`, the extra
coordinate being ignored by every projection. -/
def padGame (M : ℕ) : IGame where
  nU := 1
  nV := 1
  LA := M
  LB := 1
  edges := [(0, 0, fun _ => 0)]

end IGame

end Cslib.Complexity.Hastad
