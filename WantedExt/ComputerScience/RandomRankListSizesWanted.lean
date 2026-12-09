/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace SimpleGraph.AsymmetricPaletteSparsification

open scoped BigOperators

/-- The degree-capped list size of vertex `v`: `min(deg(v) + 1, ⌈40 n ln(n) / r⌉)`, where `n` is
the number of vertices, `deg(v)` is the degree of `v` in `G`, and `r = (π v).val + 1` is the
one-based rank of `v`. -/
noncomputable def listSize {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact min (G.degree v + 1)
    ⌈40 * (n : ℝ) * Real.log (n : ℝ) / ((π v).val + 1 : ℕ)⌉₊

/-- **List sizes from a uniformly random rank.** For an `n`-vertex graph, let
`ℓ(v) = min(deg(v) + 1, ⌈40 n ln(n) / π(v)⌉)`, where `π` is a uniformly random
bijection to the ranks `1, …, n`. The total list size is `O(n log² n)` for every
bijection, every vertex has expected list size `O(log² n)`, and every distinct
pair has expected product of list sizes `O(log⁴ n)`.

Vertices are labelled by `Fin n`, and the one-based rank is `(π v).val + 1`.
The notation `𝔼 π` is Mathlib's uniform average over all permutations. Both
factors in the product use the same permutation. A positive constant and an
eventual-size threshold are chosen uniformly before the graph, vertices, and
permutation; the threshold is at least two, as an explicit asymptotic convention.

Source: Sepehr Assadi and Helia Yazdanyar, *Simple Sublinear Algorithms for
(Delta+1) Vertex Coloring via Asymmetric Palette Sparsification*, SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629, Lemma 3.2 (List sizes). -/
theorem_wanted listSize_bounds :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)),
        (∀ π : Equiv.Perm (Fin n),
          (∑ v : Fin n, (listSize G π v : ℝ)) ≤ C * (n : ℝ) * Real.log (n : ℝ) ^ 2) ∧
        (∀ v : Fin n,
          (𝔼 π : Equiv.Perm (Fin n), (listSize G π v : ℝ)) ≤
            C * Real.log (n : ℝ) ^ 2) ∧
        (∀ u v : Fin n, u ≠ v →
          (𝔼 π : Equiv.Perm (Fin n),
            (listSize G π u : ℝ) * (listSize G π v : ℝ)) ≤
              C * Real.log (n : ℝ) ^ 4)

end SimpleGraph.AsymmetricPaletteSparsification

end
