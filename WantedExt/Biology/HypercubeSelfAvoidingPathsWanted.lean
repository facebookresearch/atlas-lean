/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Self-avoiding paths between opposite corners of the hypercube (wanted statement)

In accessibility percolation with backsteps, the candidate mutational trajectories from a
genotype to the antipodal one are the self-avoiding paths between opposite corners of the
hypercube of genotypes. Their number grows doubly exponentially in the dimension: its
logarithm is between a constant and a constant times the logarithm of the dimension, times the
number of vertices. The count is the number of elements of `SimpleGraph.Path` in the hypercube
graph `SimpleGraph.hypercubeGraph`, between the constant functions `false` and `true`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace WantedExt.Biology.HypercubeSelfAvoidingPathsWanted

/-- **Self-avoiding paths between opposite corners of the hypercube.** For $L \ge 0$ let $Q_L$
be the $L$-dimensional hypercube graph, whose vertices are the vectors in $\{0, 1\}^L$
(functions from $\{0, \dots, L - 1\}$ to the Booleans, with false for $0$ and true for $1$), two
of them adjacent when they differ in exactly one coordinate. Let $a_L$ count the self-avoiding
paths in $Q_L$ from the all-zero vector to the all-one vector, that is, the walks along its
edges, of any length, that visit no vertex twice. Then

$$\lim_{L \to \infty} \frac{\ln \ln a_L}{L} = \ln 2,$$

and, more precisely, there are constants $c > 0$ and $c' > 0$ such that

$$c \le \frac{\ln a_L}{2^L} \le c' \ln L$$

for every sufficiently large $L$.

Source: [J. Berestycki, É. Brunet and Z. Shi, *Accessibility percolation with backsteps* (§2.1,
Theorem 4, proved in §3)][berestycki2014backsteps]. -/
theorem_wanted hypercube_self_avoiding_path_count :
    Tendsto (fun L : ℕ => Real.log (Real.log
        (Nat.card ((SimpleGraph.hypercubeGraph L).Path (fun _ => false) (fun _ => true)))) / L)
      atTop (𝓝 (Real.log 2)) ∧
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ᶠ L : ℕ in atTop,
      c ≤ Real.log (Nat.card ((SimpleGraph.hypercubeGraph L).Path (fun _ => false)
          (fun _ => true))) / 2 ^ L ∧
        Real.log (Nat.card ((SimpleGraph.hypercubeGraph L).Path (fun _ => false)
          (fun _ => true))) / 2 ^ L ≤ c' * Real.log L

end WantedExt.Biology.HypercubeSelfAvoidingPathsWanted
