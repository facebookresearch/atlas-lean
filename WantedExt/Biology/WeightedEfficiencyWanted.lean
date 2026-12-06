/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Weighted efficiency and weighted cost -/

@[expose] public section

namespace WantedExt.Biology.WeightedEfficiencyWanted

open scoped BigOperators

/-- The length of a path in the complete graph, with edge lengths reciprocal to weights. -/
noncomputable def pathLength {V : Type*} (w : V → V → ℝ) {i j : V}
    (p : (⊤ : SimpleGraph V).Path i j) : ℝ :=
  (p.val.darts.map fun e => 1 / w e.fst e.snd).sum

/-- Global efficiency from weighted shortest-path distances, over ordered distinct pairs. -/
noncomputable def weightedGlobalEfficiency {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) : ℝ :=
  (∑ e ∈ (Finset.univ : Finset V).offDiag, 1 / d e.1 e.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Weighted cost, over ordered distinct pairs. -/
noncomputable def weightedCost {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) : ℝ :=
  (∑ e ∈ (Finset.univ : Finset V).offDiag, w e.1 e.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- In a finite fully weighted undirected network on at least two vertices, with symmetric
off-diagonal weights in `(0, 1]`, weighted global efficiency equals weighted cost when the
minimum weight is at least half the maximum. The factor-of-two condition is expressed
equivalently as every off-diagonal weight being at most twice every other off-diagonal weight.
The distances `d` are the attained minima of reciprocal-weight path lengths. Both quantities
sum over ordered distinct pairs, with denominator `N_V * (N_V - 1)`; diagonal weights are
unrestricted.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, Proposition 2,
https://doi.org/10.1371/journal.pone.0021570. -/
public theorem_wanted weightedGlobalEfficiency_eq_weightedCost
    (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (w d : V → V → ℝ)
    (hsymm : ∀ i j, i ≠ j → w i j = w j i)
    (hweights : ∀ i j, i ≠ j → 0 < w i j ∧ w i j ≤ 1)
    (hdist : ∀ i j, i ≠ j →
      IsLeast (Set.range (pathLength w : (⊤ : SimpleGraph V).Path i j → ℝ)) (d i j))
    (hfactor : ∀ i j u v, i ≠ j → u ≠ v → w i j ≤ 2 * w u v) :
    weightedGlobalEfficiency d = weightedCost w

end WantedExt.Biology.WeightedEfficiencyWanted
