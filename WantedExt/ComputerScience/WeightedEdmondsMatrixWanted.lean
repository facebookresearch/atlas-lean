/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatrix
public import MathlibExt.Combinatorics.IsolationLemma
public import Mathlib.Algebra.MvPolynomial.Eval

namespace Cslib.Algorithms.Lean.Matrix

open scoped BigOperators

/-- A perfect matching pairs each left vertex with a distinct right vertex along an edge. -/
@[expose] public def BipartitePerfectMatching {n : ℕ} (adj : Fin n → Fin n → Prop) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, adj i (σ i)}

/-- **The weighted Edmonds matrix of Mulmuley, Vazirani and Vazirani.** For a bipartite
graph on two parts indexed by `Fin n` and natural-number weights defined on its edges,
construct an integer matrix `B`, a perfect-matching weight function `matchingWeight`, and
an isolation predicate `isolating`. The matrix has entry `2 ^ w(i,j)` on edges and zero
elsewhere, equivalently the existing Edmonds matrix evaluated at these powers of two.
The weight of a perfect matching is the sum of its edge weights, and `isolating` holds
exactly when a unique perfect matching attains minimum weight. Perfect matchings are
represented by their left-to-right bijections. Zero weights and `n = 0` are allowed;
no perfect matching is assumed to exist.

Sources: K. Mulmuley, U. V. Vazirani and V. V. Vazirani, "Matching is as Easy as Matrix
Inversion", Combinatorica 7(1) (1987); R. Motwani and P. Raghavan, *Randomized Algorithms*,
Cambridge University Press (1995). -/
public def_wanted weightedEdmondsMatrix {n : ℕ} (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] (w : {e : Fin n × Fin n // adj e.1 e.2} → ℕ) :
    {data : _root_.Matrix (Fin n) (Fin n) ℤ × (BipartitePerfectMatching adj → ℕ) × Prop //
      (∀ i j, data.1 i j = if h : adj i j then (2 : ℤ) ^ w ⟨(i, j), h⟩ else 0) ∧
      data.1 = (edmondsMatrix adj).map (MvPolynomial.eval fun e ↦
        if h : adj e.1 e.2 then (2 : ℤ) ^ w ⟨e, h⟩ else 0) ∧
      (∀ M : BipartitePerfectMatching adj,
        data.2.1 M = ∑ i : Fin n, w ⟨(i, M.val i), M.property i⟩) ∧
      (data.2.2 ↔ ∃! M : BipartitePerfectMatching adj,
        ∀ N : BipartitePerfectMatching adj, data.2.1 M ≤ data.2.1 N)}

end Cslib.Algorithms.Lean.Matrix
