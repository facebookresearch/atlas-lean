/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# The big bang condition and leaf observation laws

A tree is a rooted digraph with positive edge lengths. The leaf laws are the shared-path Gaussian
law, its coordinatewise threshold, and the leaf marginal of the finite-state tree Markov law.
All three laws condition on a specified root state, rather than averaging over a root prior.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

@[expose] public section

namespace Domains.Biology.Phylogenetics.BigBang

/-- A rooted digraph with positive lengths on its arcs; `length` off those arcs is ignored.
The directed-tree condition is the existing `Digraph.IsRootedTree` predicate. The leaf laws and
geometric results below restrict to finite vertex types.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1).

The strictly positive length convention represents genuine edges of a metric tree; edges
of length zero are contracted before using this representation. -/
structure Tree (V : Type*) where
  /-- Arcs are directed away from the root. -/
  graph : Digraph V
  /-- Distinguished root, shared under the nesting maps. -/
  root : V
  /-- Length of an arc between the named endpoints. -/
  length : V → V → ℝ
  /-- Every vertex has the required unique rooted path. -/
  isRootedTree : graph.IsRootedTree root
  /-- An actual arc has positive length. -/
  length_pos : ∀ a b, graph.Adj a b → 0 < length a b

namespace Tree

variable {V : Type*} [Fintype V]

/-- The leaves (vertices with no outgoing arcs), including the root in a one-vertex tree.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def leaves (T : Tree V) : Finset V := by
  classical
  exact T.graph.leaves

/-- The leaf index type of the tree's observations.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1). -/
noncomputable abbrev Leaf (T : Tree V) := ↥T.leaves

/-- The length of the common portion of the root paths to `u` and `v`. An arc contributes
exactly when its child endpoint is an ancestor of both vertices, allowing equality.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Brownian model](https://arxiv.org/abs/2111.07445v1).

The finite sum over the common ancestors is an implementation of the shared-path length. -/
noncomputable def sharedDepth (T : Tree V) (u v : V) : ℝ := by
  classical
  exact ∑ e : V × V, if T.graph.Adj e.1 e.2 ∧
    Relation.ReflTransGen T.graph.Adj e.2 u ∧ Relation.ReflTransGen T.graph.Adj e.2 v
    then T.length e.1 e.2 else 0

/-- The distance of a vertex from the root.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def depth (T : Tree V) (v : V) : ℝ := T.sharedDepth v v

/-- The leaf covariance matrix in units of the Brownian variance rate. Its `i,j` entry is
exactly the shared root-path length of the two leaves.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Brownian model](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def covariance (T : Tree V) : Matrix T.Leaf T.Leaf ℝ := fun i j =>
  T.sharedDepth i.val j.val

/-- The shared-path covariance matrix is positive semidefinite, including for a one-vertex
rooted tree.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Brownian model](https://arxiv.org/abs/2111.07445v1).

Derived here by summing the positive-semidefinite rank-one contributions of the edges. -/
theorem covariance_posSemidef (T : Tree V) : T.covariance.PosSemidef := by
  classical
  let v (e : V × V) (i : T.Leaf) : ℝ :=
    if Relation.ReflTransGen T.graph.Adj e.2 i.val then 1 else 0
  let A (e : V × V) : Matrix T.Leaf T.Leaf ℝ :=
    if T.graph.Adj e.1 e.2 then T.length e.1 e.2 • Matrix.vecMulVec (v e) (v e) else 0
  have hA (e : V × V) : (A e).PosSemidef := by
    dsimp only [A]
    split_ifs with he
    · have h : (Matrix.vecMulVec (v e) (v e)).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (v e)
      exact h.smul (T.length_pos _ _ he).le
    · exact Matrix.PosSemidef.zero
  have hEq : T.covariance = ∑ e, A e := by
    ext i j
    simp only [covariance, sharedDepth, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : T.graph.Adj e.1 e.2
    · by_cases hi : Relation.ReflTransGen T.graph.Adj e.2 i.val <;>
        by_cases hj : Relation.ReflTransGen T.graph.Adj e.2 j.val <;>
        simp [A, he, v, hi, hj, Matrix.vecMulVec_apply]
    · simp [A, he]
  rw [hEq]
  exact Matrix.posSemidef_sum _ fun e _ => hA e

/-- The number of leaves after truncating the metric tree at distance `s` from the root.
Original leaves strictly below that cut in *depth* are retained; every arc whose parent is
strictly nearer than `s` and whose child is at least `s` contributes one cut endpoint.
In particular an original vertex exactly at the cut is counted only by its incoming arc.
The definition is used at positive `s`.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Definition 1](https://arxiv.org/abs/2111.07445v1).

The count by retained leaves and intersected arcs is derived here from the truncation operation. -/
noncomputable def truncatedLeafCount (T : Tree V) (s : ℝ) : ℕ := by
  classical
  exact (T.leaves.filter (fun v => T.depth v < s)).card +
    (Finset.univ.filter (fun e : V × V => T.graph.Adj e.1 e.2 ∧
      T.depth e.1 < s ∧ s ≤ T.depth e.2)).card

/-- Distance between points at depths `a` and `b` on the root paths to `u` and `v`, respectively.
It is used with `0 ≤ a ≤ depth u` and `0 ≤ b ≤ depth v`. A point can have more than one
path representative, yielding the same distances.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1), for the
metric tree and the shared length.

The minimum formula for the shared length of the two truncated paths is derived here. -/
noncomputable def pointDistance (T : Tree V) (u : V) (a : ℝ) (v : V) (b : ℝ) : ℝ :=
  a + b - 2 * min (T.sharedDepth u v) (min a b)

/-- The first tree is a rooted metric subtree of the second. Each old vertex maps to a point
on a root path of the new tree with all pairwise distances preserved, and the root maps to
depth zero. Old edges may be subdivided: old vertices need not map to new vertices.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, opening paragraph](https://arxiv.org/abs/2111.07445v1).

The distance-preserving point coordinates express inclusion in the metric realization. -/
def IsSubtree {W : Type*} [Fintype W] (T : Tree V) (U : Tree W) : Prop :=
  ∃ f : V → W × ℝ,
    (f T.root).2 = 0 ∧ (∀ v, 0 ≤ (f v).2 ∧ (f v).2 ≤ U.depth (f v).1) ∧
    ∀ u v, T.pointDistance u (T.depth u) v (T.depth v) =
      U.pointDistance (f u).1 (f u).2 (f v).1 (f v).2

/-- The Brownian leaf law with mean `μ` in every coordinate and covariance
`σ²` times the shared-root-path matrix. The source parameter is `σ > 0`.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, Brownian model](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def brownianLaw [DecidableEq V] (T : Tree V) (μ σ : ℝ) :
    Measure (EuclideanSpace ℝ T.Leaf) :=
  multivariateGaussian (WithLp.toLp 2 fun _ => μ) (σ ^ 2 • T.covariance)

/-- The two states of the liability threshold: `true` means nonnegative (the paper's `+1`),
and `false` means negative (the paper's `−1`).

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, threshold model](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def thresholdState (x : ℝ) : Bool := decide (0 ≤ x)

/-- The leaf observation law after thresholding every Brownian liability coordinate at zero.
The root target is the threshold of its underlying liability.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, threshold model](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def thresholdLaw [DecidableEq V] (T : Tree V) (μ σ : ℝ) :
    Measure (T.Leaf → Bool) :=
  (T.brownianLaw μ σ).map (fun y i => thresholdState (y i))

/-- The CTMC leaf law given root state `a`, formed from the product of the transition
probabilities over the arcs for each full labelling with that root. Point masses are placed
at each labelling's restriction to the leaves, thereby summing out all internal states.
The source's probability model uses a rate matrix.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, discrete models](https://arxiv.org/abs/2111.07445v1).

This finite marginal is derived here from the conditional independence of descendant branches. -/
noncomputable def discreteLaw {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (T : Tree V) (Q : Matrix S S ℝ) (a : S) : Measure (T.Leaf → S) := by
  classical
  exact ∑ z : V → S, if z T.root = a then
    ENNReal.ofReal (∏ e : V × V, if T.graph.Adj e.1 e.2 then
      ctmcTransition Q (T.length e.1 e.2) (z e.1) (z e.2) else 1) •
      Measure.dirac (fun i : T.Leaf => z i.val) else 0

end Tree

/-- A rate matrix is regular in the sense used here when all distinct root states give
distinct rows of the transition matrix at each nonnegative time, and each ordered pair of
states (including equal states) has a positive transition probability at some positive time.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, discrete models and Lemma 2](https://arxiv.org/abs/2111.07445v1). -/
def IsRegularDiscrete {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) : Prop :=
  IsRateMatrix Q ∧ (∀ t ≥ 0, Function.Injective (ctmcTransition Q t)) ∧
    ∀ i j, ∃ t > (0 : ℝ), 0 < ctmcTransition Q t i j

variable {V : ℕ → Type*} [∀ n, Fintype (V n)]

/-- The big bang condition: for every positive cut depth, the number of leaves of the
truncated trees tends to infinity.

Source: Ho and Dinh, [arXiv:2111.07445v1, Definition 1](https://arxiv.org/abs/2111.07445v1). -/
def BigBangCondition (T : ∀ n, Tree (V n)) : Prop :=
  ∀ s > 0, Tendsto (fun n => (T n).truncatedLeafCount s) atTop atTop

/-- Each tree is a rooted metric subtree of its successor.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1). -/
def Nested (T : ∀ n, Tree (V n)) : Prop := ∀ n, (T n).IsSubtree (T (n + 1))

/-- One finite bound applies to the root-to-leaf depths in all trees.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1). -/
def BoundedHeight (T : ∀ n, Tree (V n)) : Prop :=
  ∃ H : ℝ, ∀ n, ∀ i : (T n).Leaf, (T n).depth i.val ≤ H

/-- The existence of a sequence of measurable estimators, independent of the unknown parameter,
for which the real set mass of an error of at least `ε` tends to zero for every parameter and
`ε > 0`. The observation space may change with the tree. For probability laws and measurable
error events, this is convergence in probability to the target.

Source: Ho and Dinh, [arXiv:2111.07445v1, §3, Theorems 2–5](https://arxiv.org/abs/2111.07445v1).

The varying-space formulation expresses pointwise consistency in that probability setting.
For general measures the definition uses Mathlib's totalized `Measure.real` of the error set. -/
def ConsistentlyEstimable {A B : Type*} {Y : ℕ → Type*} [MetricSpace B]
    [MeasurableSpace B] [∀ n, MeasurableSpace (Y n)]
    (law : ∀ n, A → Measure (Y n)) (target : A → B) : Prop :=
  ∃ est : ∀ n, Y n → B, (∀ n, Measurable (est n)) ∧
    ∀ a ε, 0 < ε → Tendsto (fun n => (law n a).real {y | ε ≤ dist (est n y) (target a)})
      atTop (𝓝 0)

/-- The existence of measurable classifiers, independent of the unknown parameter, for which
the real set mass of a wrong classification tends to zero for every parameter. For probability
laws and measurable error events, this is consistency for discrete states in varying observation
spaces. For general measures it uses Mathlib's totalized `Measure.real` of the error set.

Source: Ho and Dinh, [arXiv:2111.07445v1, Lemma 2 and Theorems 4–5](https://arxiv.org/abs/2111.07445v1). -/
def ConsistentlyClassifies {A B : Type*} {Y : ℕ → Type*} [MeasurableSpace B]
    [∀ n, MeasurableSpace (Y n)] (law : ∀ n, A → Measure (Y n)) (target : A → B) : Prop :=
  ∃ est : ∀ n, Y n → B, (∀ n, Measurable (est n)) ∧
    ∀ a, Tendsto (fun n => (law n a).real {y | est n y ≠ target a}) atTop (𝓝 0)

end Domains.Biology.Phylogenetics.BigBang
