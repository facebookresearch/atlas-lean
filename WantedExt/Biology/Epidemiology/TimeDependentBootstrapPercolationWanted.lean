/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Time-dependent bootstrap percolation

In `F(t)`-bootstrap percolation a vertex joins the infected set at time `t + 1` once at least
`F t` of its neighbours are infected at time `t`, so the number of infected neighbours an
infection needs changes with time. A percolating set is an initially infected set that infects
the whole graph in finite time, and it is minimal when no proper subset of it percolates.

Two results of the source are stated here. A percolation function that attains its minimum `m`
infinitely often gives the same final infected set, the same percolating sets and the same
critical probability of infection as classical `m`-bootstrap percolation. On a finite rooted
tree, a greedy procedure that seeds the vertices it cannot infect otherwise and passes
infection deadlines up to parents returns a smallest minimal percolating set.

Neighbours are counted with `Set.encard`, which is `⊤` on an infinite set, so the threshold
test grows with the infected set on every graph.

## References

* Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious diseases",
  arXiv:1911.01988 (2019), Definition 2, Proposition 4 and Theorem 23,
  https://doi.org/10.48550/arXiv.1911.01988.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace WantedExt.Biology.Epidemiology.TimeDependentBootstrapPercolationWanted

variable {V : Type*}

/-- One step of `F(t)`-bootstrap percolation on a graph `G`: at time `t` every vertex with at
least `F t` infected neighbours joins the infected set `A`.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 2,
https://doi.org/10.48550/arXiv.1911.01988. -/
def infectionStep (G : SimpleGraph V) (F : ℕ → ℕ) (t : ℕ) (A : Set V) : Set V :=
  A ∪ {v | (F t : ℕ∞) ≤ (G.neighborSet v ∩ A).encard}

/-- The set of vertices infected at time `t` by `F(t)`-bootstrap percolation on `G` started from
the initially infected set `A₀`.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 2,
https://doi.org/10.48550/arXiv.1911.01988. -/
def infected (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) : ℕ → Set V
  | 0 => A₀
  | t + 1 => infectionStep G F t (infected G F A₀ t)

/-- The final infected set `A_∞` of `F(t)`-bootstrap percolation started from `A₀`: the union of
the infected sets over all times.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 2,
https://doi.org/10.48550/arXiv.1911.01988. -/
def finalInfected (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) : Set V :=
  ⋃ t, infected G F A₀ t

/-- `A₀` is a percolating set: every vertex is infected at some finite time.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 10,
https://doi.org/10.48550/arXiv.1911.01988. -/
def Percolates (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) : Prop :=
  ∃ t, infected G F A₀ t = Set.univ

/-- `A` is a minimal percolating set: it percolates, and removing any one of its vertices leaves
a set that does not.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 10,
https://doi.org/10.48550/arXiv.1911.01988. -/
def MinimalPercolating (G : SimpleGraph V) (F : ℕ → ℕ) (A : Set V) : Prop :=
  Percolates G F A ∧ ∀ v ∈ A, ¬ Percolates G F (A \ {v})

/-- `A` is a smallest minimal percolating set: a minimal percolating set whose size is least
among the minimal percolating sets.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Section 6 and Theorem 23,
https://doi.org/10.48550/arXiv.1911.01988. -/
def SmallestMinimalPercolating (G : SimpleGraph V) (F : ℕ → ℕ) (A : Set V) : Prop :=
  MinimalPercolating G F A ∧ ∀ B, MinimalPercolating G F B → A.encard ≤ B.encard

/-- The critical probability of infection: the infimum of the probabilities `p` for which an
initially infected set holding each vertex independently with probability `p` percolates with
probability at least `1 / 2`. The value of `setBer(univ, p)` on the percolation event is an
outer measure, so no measurability of that event is needed.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Section 3, the paragraph before Proposition 4, which calls
`p_c` the probability of infection at which the probability of percolation is `1 / 2`;
the infimum form is used here. https://doi.org/10.48550/arXiv.1911.01988 -/
noncomputable def criticalProbability (G : SimpleGraph V) (F : ℕ → ℕ) : I :=
  sInf {p : I | 1 / 2 ≤ setBernoulli (Set.univ : Set V) p {A | Percolates G F A}}

/-- `v` is isolated for the initially infected set `A₀` and the deadline `d`: no single vertex
other than `v`, added to `A₀`, infects `v` at any time up to `d`. The source's definition is the
deadline-free case `d = ⊤`; its test for isolation, and the algorithm, use this deadline form,
with `d` the latest time at which `v` is still allowed to be infected.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 16 and Lemma 18,
https://doi.org/10.48550/arXiv.1911.01988. -/
def Isolated (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) (d : ℕ∞) (v : V) : Prop :=
  ∀ w, w ≠ v → ∀ t : ℕ, (t : ℕ∞) ≤ d → v ∉ infected G F (insert w A₀) t

/-- The first time at which at least `i` neighbours of `v` are infected, percolating from `A₀`,
and `⊤` when there is no such time; it is `0` for `i = 0`.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), the function `N` of Lemma 18,
https://doi.org/10.48550/arXiv.1911.01988. -/
noncomputable def neighbourTime (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) (v : V) (i : ℕ) :
    ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t | (i : ℕ∞) ≤ (G.neighborSet v ∩ infected G F A₀ t).encard})

/-- The latest time, no later than the deadline `d`, at which one further infected neighbour
still infects `v`: the largest positive `t ≤ d` for which `v` has at least `i + 1` neighbours,
`i` of them infected before `t`, and `F (t - 1) ≤ i + 1`. It is `⊤` when the current set
already infects `v` by the deadline, so that the algorithm then leaves the deadline of the
parent of `v` alone.

Three things differ from the source's Definition 20, which the statement needs: the threshold
is read at `t - 1`, because `infectionStep` applies `F t` to pass from time `t` to time
`t + 1`, while the source's algorithm indexes the percolation function by the time of the
infection; `i + 1` neighbours must exist, since the one further infected neighbour has to be
one of them; and a vertex the current set already infects in time keeps its parent's deadline,
which the source's Step 3 lowers even then, which can make the procedure return a set that is
not smallest. The source does not prove this corrected form.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 20,
https://doi.org/10.48550/arXiv.1911.01988. -/
noncomputable def tP (G : SimpleGraph V) (F : ℕ → ℕ) (A₀ : Set V) (d : ℕ∞) (v : V) : ℕ∞ :=
  letI := Classical.propDecidable (∃ t : ℕ, (t : ℕ∞) ≤ d ∧ v ∈ infected G F A₀ t)
  if ∃ t : ℕ, (t : ℕ∞) ≤ d ∧ v ∈ infected G F A₀ t then ⊤
  else
    sSup ((Nat.cast : ℕ → ℕ∞) ''
      {t | 0 < t ∧ (t : ℕ∞) ≤ d ∧ ∃ i : ℕ, (i : ℕ∞) + 1 ≤ (G.neighborSet v).encard ∧
        neighbourTime G F A₀ v i < (t : ℕ∞) ∧ F (t - 1) ≤ i + 1})

/-- The deadlines `d` with the deadline of `x` lowered to `t`, when `t` is smaller than the
deadline `x` already has.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Theorem 23, Step 3,
https://doi.org/10.48550/arXiv.1911.01988. -/
noncomputable def lowerDeadline (d : V → ℕ∞) (x : V) (t : ℕ∞) : V → ℕ∞ :=
  letI : DecidableEq V := Classical.decEq V
  Function.update d x (min (d x) t)

/-- `GreedyReaches G F r par A₀ d C A`: a run of the source's algorithm on the tree `G` rooted at
`r` with parent function `par`, started from the initially infected set `A₀`, the deadlines `d`
and the set `C` of vertices already considered, ends with the initially infected set `A`.

The run stops as soon as the current set percolates (Step 2). Otherwise it considers a vertex
`v` that has not been considered yet and is furthest from the root, choosing an isolated one
when some unconsidered vertex at that distance is isolated (Step 3). An isolated `v`, and the
root, are added to the initially infected set; any other `v` instead lowers the deadline of its
parent to `tP v - 1`, which leaves that deadline alone when the current set already infects `v`
in time, as `tP` says. Either way `v` becomes considered (Step 3), and the run continues
(Step 4). Every tie-breaking is covered, since the relation holds for each admissible choice.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Theorem 23, Steps 1 to 4, with the correction `tP`
describes, which the source does not prove.
https://doi.org/10.48550/arXiv.1911.01988 -/
inductive GreedyReaches (G : SimpleGraph V) (F : ℕ → ℕ) (r : V) (par : V → V) :
    Set V → (V → ℕ∞) → Set V → Set V → Prop
  | done (A₀ : Set V) (d : V → ℕ∞) (C : Set V) (hpercolates : Percolates G F A₀) :
      GreedyReaches G F r par A₀ d C A₀
  | seed (A₀ : Set V) (d : V → ℕ∞) (C : Set V) (v : V) (A : Set V)
      (hopen : ¬ Percolates G F A₀) (hnew : v ∉ C)
      (hfurthest : ∀ u, u ∉ C → G.dist r u ≤ G.dist r v)
      (hpreferIsolated : ∀ u, u ∉ C → G.dist r u = G.dist r v →
        Isolated G F A₀ (d u) u → Isolated G F A₀ (d v) v)
      (hseed : Isolated G F A₀ (d v) v ∨ v = r)
      (hrest : GreedyReaches G F r par (insert v A₀) d (insert v C) A) :
      GreedyReaches G F r par A₀ d C A
  | delay (A₀ : Set V) (d : V → ℕ∞) (C : Set V) (v : V) (A : Set V)
      (hopen : ¬ Percolates G F A₀) (hnew : v ∉ C)
      (hfurthest : ∀ u, u ∉ C → G.dist r u ≤ G.dist r v)
      (hpreferIsolated : ∀ u, u ∉ C → G.dist r u = G.dist r v →
        Isolated G F A₀ (d u) u → Isolated G F A₀ (d v) v)
      (hnotIsolated : ¬ Isolated G F A₀ (d v) v) (hnotRoot : v ≠ r)
      (hrest : GreedyReaches G F r par A₀
        (lowerDeadline d (par v) (tP G F A₀ (d v) v - 1)) (insert v C) A) :
      GreedyReaches G F r par A₀ d C A

/-- **Smallest minimal percolating sets of `F(t)`-bootstrap percolation on trees**
(Luo and Schaposnik 2019, Proposition 4 and Theorem 23).

In `F(t)`-bootstrap percolation on a graph `G`, a vertex with at least `F t` infected neighbours
at time `t` is infected at time `t + 1`.

Conclusions:

* reduction to a classical threshold: if `m` is the least value of the percolation function and
  `F t = m` for arbitrarily large `t`, then for every initially infected set `F(t)`-bootstrap
  percolation and `m`-bootstrap percolation have the same final infected set, the same
  percolating sets, and hence the same critical probability of infection;
* the greedy algorithm on trees: on a finite tree rooted at `r`, where `par v` is the neighbour
  of `v` on the path to the root, some run of the algorithm of `GreedyReaches` from the empty
  initially infected set, the deadlines `⊤` and no vertex considered reaches an output, and
  every output of such a run is a smallest minimal percolating set.

The parent function is tied to the tree by the hypothesis that `par v` is a neighbour of `v`
one step closer to the root. The finite tree, and the nonempty vertex type the root provides,
are the background conditions of the algorithm.

The source proves the equality of the final infected sets in the proof of Proposition 4, whose
statement is the equality of the critical probabilities; the equality of the percolating sets
is derived here. The algorithm is the source's Theorem 23 with the correction that `tP`
describes, which the source does not prove: its Step 3 lowers the deadline of the parent of a
vertex the current set already infects in time, and then the procedure can return a set that is
not smallest.

Not stated here: that the algorithm runs in time `O(tn)` for `n` vertices and percolation time
`t`, which the source's last section argues and which needs a cost model; the source's
simulations of the sizes of minimal percolating sets under different percolation functions; and
its bounds for regular trees.

Source: Y. Luo and L. P. Schaposnik, "Minimal percolating sets for mutating infectious
diseases", arXiv:1911.01988 (2019), Definition 2, Proposition 4 and Theorem 23,
https://doi.org/10.48550/arXiv.1911.01988. -/
public theorem_wanted fBootstrapPercolation_smallestMinimalPercolatingSet
    (G : SimpleGraph V) (F : ℕ → ℕ) :
    (∀ m : ℕ, (∀ t, m ≤ F t) → (∀ T : ℕ, ∃ t, T ≤ t ∧ F t = m) →
      (∀ A₀ : Set V, finalInfected G F A₀ = finalInfected G (fun _ => m) A₀) ∧
      (∀ A₀ : Set V, Percolates G F A₀ ↔ Percolates G (fun _ => m) A₀) ∧
      criticalProbability G F = criticalProbability G (fun _ => m)) ∧
    (∀ [Finite V] (r : V) (par : V → V), G.IsTree →
      (∀ v, v ≠ r → G.Adj v (par v) ∧ G.dist r (par v) + 1 = G.dist r v) →
      (∃ A, GreedyReaches G F r par ∅ (fun _ => ⊤) ∅ A) ∧
      (∀ A, GreedyReaches G F r par ∅ (fun _ => ⊤) ∅ A →
        SmallestMinimalPercolating G F A))

end WantedExt.Biology.Epidemiology.TimeDependentBootstrapPercolationWanted
