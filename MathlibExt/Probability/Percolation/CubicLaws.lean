/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/CriticalZ3.lean` (openai, math at
3344da59991ed94f9ba711217b29c1d760badfa6):
Copyright (c): no holder is named in the upstream source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (the repository's attribution).
Adapted portion: `bondCritical` and `siteCritical` (source lines 50–54).
-/

module

public import Mathlib.Order.Interval.Set.ProjIcc
public import MathlibExt.Probability.Percolation.TildePc

/-!
# Cubic bond and site percolation and their origin thresholds

On `ℤ³`, bond percolation uses one bit per positive coordinate step and allows traversal in either
orientation. Site percolation uses one bit per vertex and keeps a nearest-neighbor edge only if both
endpoints are open. The two cluster definitions use finite reachability; a length-zero path always
counts for bonds but counts for sites only when its vertex is open.

Each law is the independent Bernoulli product on its own index set with the real parameter clamped
to `[0, 1]`. Each critical parameter is the real infimum of the parameters in `[0, 1]` for which the
corresponding infinite-origin-cluster event has positive probability.

## References

* OpenAI, *Critical bond and site percolation on the cubic lattice*, September 24, 2026,
  §1, pp. 1 and 3 (the origin thresholds and the connection conventions).
* OpenAI, [`lean/ComparatorChallenges/CriticalZ3.lean`, lines 9–54][critical-z3],
  for the positive-direction labels and the clamping convention as well as the models.

[critical-z3]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalZ3.lean#L9-L54
-/

@[expose] public section

open MeasureTheory StatMech.Lattice

namespace StatMech.Percolation.Cubic

/-- **Cubic bond labels.** A bond label `(x, i)` consists of its lower endpoint `x ∈ ℤ³` and its
positive coordinate direction `i : Fin 3`. It represents the unordered edge from `x` to
`x + eᵢ`, with `eᵢ` the unit vector in direction `i`. -/
abbrev Bond : Type := Site 3 × Fin 3

/-- **Open bond graph.** Given a Boolean configuration on the cubic bond labels, join the endpoints
of each bond `(x, i)` with bit `true`. Both traversal directions use the bit at `(x, i)`, where `x`
is the lower endpoint of the coordinate step. -/
def bondGraph (ω : ConfigSpace Bond) : SimpleGraph (Site 3) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, ω (x, i) = true ∧ y = coordShift x i 1

/-- **Open site graph.** Given a Boolean configuration on the vertices of `ℤ³`, keep a lattice edge
exactly when both endpoints have bit `true`. All vertices remain in the graph, with closed vertices
isolated. -/
def siteGraph (ω : ConfigSpace (Site 3)) : SimpleGraph (Site 3) :=
  ((hypercubicLattice 3).induce {x | ω x = true}).spanningCoe

/-- **Cubic bond cluster.** The cluster of `x ∈ ℤ³` is the set of vertices reachable from `x` by a
finite path of open bonds. The length-zero path counts, so the cluster always contains `x`. -/
def bondCluster (ω : ConfigSpace Bond) (x : Site 3) : Set (Site 3) :=
  {y | (bondGraph ω).Reachable x y}

/-- **Cubic site cluster.** At an open site `x ∈ ℤ³`, the cluster is the set of vertices reachable
from `x` by a finite nearest-neighbor path with all vertices open, including the length-zero path
at `x`. At a closed site the cluster is empty. -/
def siteCluster (ω : ConfigSpace (Site 3)) (x : Site 3) : Set (Site 3) :=
  {y | ω x = true ∧ (siteGraph ω).Reachable x y}

/-- **Cubic Bernoulli bond law.** For any `p : ℝ`, the bits at the cubic bond labels are
independent, with mass `max 0 (min 1 p)` on `true` and the complementary mass on `false` at each
label. See `CriticalZ3.lean`, lines 41–45. -/
noncomputable def bondLaw (p : ℝ) : Measure (ConfigSpace Bond) :=
  let q := Set.projIcc (0 : ℝ) 1 zero_le_one p
  bernoulliProductMeasure (Real.toNNReal q) (Real.toNNReal_le_one.mpr q.2.2)

/-- **Cubic Bernoulli site law.** For any `p : ℝ`, the bits at the vertices of `ℤ³` are independent,
with mass `max 0 (min 1 p)` on `true` and the complementary mass on `false` at each vertex.
See `CriticalZ3.lean`, lines 41–48. -/
noncomputable def siteLaw (p : ℝ) : Measure (ConfigSpace (Site 3)) :=
  let q := Set.projIcc (0 : ℝ) 1 zero_le_one p
  bernoulliProductMeasure (Real.toNNReal q) (Real.toNNReal_le_one.mpr q.2.2)

/-- **Cubic bond origin threshold.** The real infimum of the parameters `p ∈ [0, 1]` for which the
bond cluster of `0 ∈ ℤ³` is infinite with positive probability under `bondLaw p`.
See `CriticalZ3.lean`, lines 50–51. -/
noncomputable def bondCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < bondLaw p {ω | (bondCluster ω 0).Infinite}}

/-- **Cubic site origin threshold.** The real infimum of the parameters `p ∈ [0, 1]` for which the
site cluster of `0 ∈ ℤ³` is infinite with positive probability under `siteLaw p`.
See `CriticalZ3.lean`, lines 53–54. -/
noncomputable def siteCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < siteLaw p {ω | (siteCluster ω 0).Infinite}}

end StatMech.Percolation.Cubic
