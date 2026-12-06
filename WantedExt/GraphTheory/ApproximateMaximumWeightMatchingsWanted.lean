/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open scoped NNReal

/-- The total weight `∑_{e ∈ E(M)} w(e)` of a subgraph `M`, counting each undirected edge once;
`M` need not be a matching. For a matching this is Duan and Pettie's weight: "The weight of a
matching is the sum of its edge weights." (Duan and Pettie, Journal of the ACM 61 (2014), §1,
p. 1:2.) -/
noncomputable def matchingWeight {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (M : G.Subgraph) : ℝ≥0 := by
  classical
  letI : Finite (Sym2 V) := Quot.finite _
  letI := Fintype.ofFinite M.edgeSet
  exact ∑ e : M.edgeSet, w ⟨e.val, M.edgeSet_subset e.property⟩

/-- A `(1 - ε)`-approximate maximum weight matching: `M` is a matching, `0 < ε < 1`, and
`(1 - ε) w(M') ≤ w(M)` for every matching `M'`. -/
def IsApproximateMaximumWeightMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (ε : ℝ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ 0 < ε ∧ ε < 1 ∧
    ∀ M' : G.Subgraph, M'.IsMatching →
      (1 - ε) * (matchingWeight w M' : ℝ) ≤ (matchingWeight w M : ℝ)

/-- A `(1 + ε)`-approximate maximum matching: `M` is a matching, `0 < ε < 1`, and
`ν(G) ≤ (1 + ε) |M|`, where `ν(G)` is the maximum matching cardinality; the factor multiplies
the candidate's size, not the optimum. -/
def IsApproximateMaximumMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    (ε : ℝ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ 0 < ε ∧ ε < 1 ∧
    (matchingNum G : ℝ) ≤ (1 + ε) * (M.edgeSet.ncard : ℝ)

/-- **Bounded integer weights and exactness of sufficiently accurate approximations.**
For a finite simple graph with `n` vertices and integer edge weights in `{0, …, N}`,
every matching has weight at most `n * N / 2`, hence so does the optimum.
A `(1 - ε)`-approximate maximum weight matching is optimal if `ε < 2 / (n * N)`.
The approximation predicate includes `0 < ε < 1`. If `n * N = 0`, all matching
weights are zero; the bound still applies, and the strict reciprocal condition
has no solutions under Lean's total division convention.
The definitions above also record the unweighted convention `(1 + ε) * |M| ≥ ν(G)`.

Source version: Duan and Pettie's rounding display uses `|M*| ≤ n/2` (§2), and their scaling
algorithm assumes weights `w : E → {1, 2, …, N}` (p. 1:9). This statement extends that setting to
zero weights and an arbitrary bound `N`; for `n N > 0` the threshold follows because the integer
gap `OPT − w(M)` is at most `ε OPT ≤ ε n N / 2 < 1`.

Sources: R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight
Matching", Journal of the ACM 61 (2014), §1 (p. 1:2) and §2 (p. 1:9);
R. Duan, S. Pettie and H.-H. Su,
"Scaling Algorithms for Weighted Matching in General Graphs", ACM Transactions
on Algorithms 14 (2018), https://arxiv.org/abs/1411.1919.
-/
public theorem_wanted integer_weight_approximation_is_optimal {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : G.edgeSet → ℕ) (N : ℕ) (hw : ∀ e, w e ≤ N) :
    (∀ M : G.Subgraph, M.IsMatching →
      (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) ≤
        (Nat.card V : ℝ) * (N : ℝ) / 2) ∧
    (∀ (ε : ℝ) (M : G.Subgraph),
      IsApproximateMaximumWeightMatching (fun e => (w e : ℝ≥0)) ε M →
      ε < 2 / ((Nat.card V : ℝ) * (N : ℝ)) →
      ∀ M' : G.Subgraph, M'.IsMatching →
        matchingWeight (fun e => (w e : ℝ≥0)) M' ≤
          matchingWeight (fun e => (w e : ℝ≥0)) M)

end MathlibExt.Combinatorics.Matching
