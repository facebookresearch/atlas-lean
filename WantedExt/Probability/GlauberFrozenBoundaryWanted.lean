/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.KolmogorovCycleNecessity

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Probability.GlauberFrozenBoundaryWanted

open Classical in
/-- The single-site heat-bath probability from `x` to `y`: resample at `w` uniformly
among colors absent from its neighbors, or hold at `x` if no color is available. -/
noncomputable def heatBathProbability {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (x y : V → Fin (q + 1)) (w : V) : ℝ :=
  let A := (Finset.univ : Finset (Fin (q + 1))) \ (G.neighborFinset w).image x
  if A.Nonempty then
    if (∀ v ≠ w, y v = x v) ∧ y w ∈ A then (A.card : ℝ)⁻¹ else 0
  else if y = x then 1 else 0

open Classical in
/-- **Glauber dynamics with a frozen boundary.** On a finite nonempty simple graph `G`,
use the positive palette `Fin (q + 1)` (a relabeling of `1, …, q + 1`) and a nonempty
update set `U`. The requested pair consists of a stochastic matrix on all color maps,
including improper ones, indexed by the enumeration `e`, and a frozen-boundary set
function. Each step chooses `w` uniformly in `U` and resamples only its color uniformly
among colors absent from its neighbors in the input map; if none are available, it holds.
For every proper baseline `b`, the set consists exactly of proper maps agreeing with `b`
outside `U`. With `U = Finset.univ`, the matrix is the standard all-vertex heat-bath
update, with the specified empty-availability holding convention. The finite graph has
a maximum degree, but this definition requires no degree bound.

Source: David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed.,
American Mathematical Society, 2017, §14.3, pp. 206–207, Figure 14.2, for the all-vertex
heat-bath update. Here update sites are restricted to `U` and empty availability means
holding at the input map. -/
public def_wanted glauberFrozenBoundary {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (q M : ℕ) (U : Finset V) (hU : U.Nonempty)
    (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) :
    { PX : StochasticMatrix M × (G.Coloring (Fin (q + 1)) → Set (V → Fin (q + 1))) //
      (∀ x y : V → Fin (q + 1),
        PX.1.prob (e x) (e y) = (U.card : ℝ)⁻¹ * ∑ w ∈ U, heatBathProbability G x y w) ∧
      (∀ (b : G.Coloring (Fin (q + 1))) (x : V → Fin (q + 1)),
        x ∈ PX.2 b ↔
          (∀ ⦃v w⦄, G.Adj v w → x v ≠ x w) ∧ (∀ v ∉ U, x v = b v)) }

end MathlibExt.Probability.GlauberFrozenBoundaryWanted
