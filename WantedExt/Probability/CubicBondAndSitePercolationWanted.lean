/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace MathlibExt.Probability.CubicBondAndSitePercolationWanted

/-- Vertices of the cubic lattice `ℤ³`. -/
abbrev Vertex : Type := Fin 3 → ℤ

/-- An undirected bond indexed by its lower endpoint and positive coordinate direction. -/
abbrev Bond : Type := Vertex × Fin 3

/-- The endpoint one step in positive coordinate direction `i` from `x`. -/
def positiveNeighbour (x : Vertex) (i : Fin 3) : Vertex :=
  Function.update x i (x i + 1)

/-- The undirected graph of open bonds. -/
def bondGraph (ω : Bond → Bool) : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin 3, y = positiveNeighbour x i ∧ ω (x, i) = true

/-- The bond cluster includes its starting vertex via the length-zero path. -/
def bondCluster (ω : Bond → Bool) (x : Vertex) : Set Vertex :=
  {y | (bondGraph ω).Reachable x y}

/-- Nearest-neighbour site edges require both endpoints to be open. -/
def siteGraph (ω : Vertex → Bool) : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun x y =>
    ω x = true ∧ ω y = true ∧ ∃ i : Fin 3, y = positiveNeighbour x i

/-- The site cluster is empty at a closed vertex. -/
def siteCluster (ω : Vertex → Bool) (x : Vertex) : Set Vertex :=
  {y | ω x = true ∧ (siteGraph ω).Reachable x y}

/-- Independent Bernoulli trials on bonds, with the real parameter clamped to `[0, 1]`. -/
noncomputable def bondLaw (p : ℝ) : MeasureTheory.Measure (Bond → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ : Bond =>
    ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

/-- Independent Bernoulli trials on vertices, with the real parameter clamped to `[0, 1]`. -/
noncomputable def siteLaw (p : ℝ) : MeasureTheory.Measure (Vertex → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ : Vertex =>
    ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

/-- The bond and site origin thresholds for cubic percolation. Bonds are indexed by a vertex
and one of three positive directions, but connectivity is undirected. Each law is a Bernoulli
product measure with its real parameter clamped to `[0, 1]`. Bond clusters include
length-zero paths; site edges require both endpoints open, and closed sites have empty clusters.
Each threshold is the infimum of parameters in `[0, 1]` giving positive probability that the
corresponding origin cluster is infinite.

Source: `CriticalZ3.lean`, lines 9–54,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalZ3.lean#L9-L54.
-/
public def_wanted cubicBondAndSitePercolation :
  { thresholds : ℝ × ℝ //
    thresholds.1 = sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧
      0 < bondLaw p {ω | (bondCluster ω 0).Infinite}} ∧
    thresholds.2 = sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧
      0 < siteLaw p {ω | (siteCluster ω 0).Infinite}} }

end MathlibExt.Probability.CubicBondAndSitePercolationWanted
