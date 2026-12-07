/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Fixation bound from the average out-degree -/

@[expose] public section

namespace WantedExt.Biology.FixationAverageOutDegreeWanted

open Finset Filter Topology

/-- Fitness of a parent: `r` on mutant vertices and `1` on resident vertices. -/
def fitness {V : Type*} [DecidableEq V] (r : ℝ) (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then r else 1

/-- Mutant set after parent `u` fills the vacancy at `v`. -/
def replace {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) : Finset V :=
  if u ∈ S then insert v S else S.erase v

/-- Death-Birth transition probabilities: death is uniform, and a replacement parent is
chosen with probability proportional to its incoming edge weight times its fitness. -/
noncomputable def transitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (r : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T => (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ u,
    W u v * fitness r S u / (∑ u', W u' v * fitness r S u') *
      if replace S u v = T then 1 else 0

/-- Fixation probability from `S`, the limit of the probabilities of being all-mutant after
`n` steps. Under the theorem's hypotheses, the all-mutant state is absorbing. -/
noncomputable def fixationProbFrom {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n : ℕ => (transitionMatrix W r ^ n) S univ

/-- Fixation probability of one initial mutant placed uniformly over the vertices. -/
noncomputable def fixationProb {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (r : ℝ) : ℝ :=
  (∑ v, fixationProbFrom W r {v}) / Fintype.card V

/-- Average number of positive-weight outgoing edges; edge weights are not summed. -/
noncomputable def averageOutDegree {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) : ℝ := by
  classical
  exact (∑ u, ((univ.filter fun v => 0 < W u v).card : ℝ)) / Fintype.card V

/-- On a finite nonempty strongly connected population with nonnegative directed edge weights
and no self-loops, a uniformly placed single mutant of fitness `r > 1` under death-Birth
updating has fixation probability at most `d * r / (d * r + d + r - 1)`, where `d` counts
positive-weight outgoing edges on average. Residents have fitness `1`. The rational bound
tends to `d / (d + 1)` as fitness tends to infinity, and fixation probability is uniformly
at most `d / (d + 1) < 1`.

Nonemptiness makes uniform placement meaningful. `Matrix.IsIrreducible` includes nonnegative
weights and positive-length connectivity; together with the absence of self-loops it excludes
a one-vertex population and ensures positive replacement denominators. The limit conclusion
concerns the rational bound, without asserting a limit for fixation probability itself.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak,
"Limits on amplifiers of natural selection under death-Birth updating",
PLoS Computational Biology 16 (2020), e1007494, Lemma 1 and S1 Appendix,
https://doi.org/10.1371/journal.pcbi.1007494. -/
public theorem_wanted fixationProb_le_averageOutDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (W : Matrix V V ℝ) (hW : W.IsIrreducible)
    (hloop : ∀ v, W v v = 0) (r : ℝ) (hr : 1 < r) :
    fixationProb W r ≤
        averageOutDegree W * r / (averageOutDegree W * r + averageOutDegree W + r - 1) ∧
      Tendsto
        (fun s : ℝ =>
          averageOutDegree W * s / (averageOutDegree W * s + averageOutDegree W + s - 1))
        atTop (𝓝 (averageOutDegree W / (averageOutDegree W + 1))) ∧
      fixationProb W r ≤ averageOutDegree W / (averageOutDegree W + 1) ∧
      averageOutDegree W / (averageOutDegree W + 1) < 1

end WantedExt.Biology.FixationAverageOutDegreeWanted
