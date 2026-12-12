/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Domains.Biology.Ecology.MoranAmplifierBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Strongly connected digraphs without a fixation phase transition

Goldberg, Lapinskas and Richerby study the Moran process on a strongly
connected digraph `G`: a vertex reproduces with probability proportional to
its fitness and its offspring replaces the individual at a uniformly random
out-neighbour, mutants have fitness `r` and residents fitness `1`, and
`fixationProb` is the probability that the mutants take over when the single
initial mutant is placed at a uniformly random vertex.

On undirected graphs the fixation probability has a phase transition at
`r = 1`. The source shows that on digraphs it need not: there is a family of
strongly connected digraphs on which the fixation probability is `Θ(1/n)` for
every fixed `r`, advantageous or not. `suppressor k a` is the family: on
`w₁, …, w_{ka}, v₁, …, v_k` it has the directed cycle
`w₁ → ⋯ → w_{ka} → v_k → ⋯ → v₁ → w₁` together with an arc from each `w` of
the `i`-th block of `a` consecutive `w`s to `vᵢ`, so it has `k(a + 1)`
vertices. Vertices are `Fin (k * a) ⊕ Fin k`, the `i`-th block is
`{j // j / a = i}`, and the cycle and block arcs are as the page writes them.

The process is the repository's: `BdDbMoran.bdMatrix` on the weight matrix
`MoranAmplifierBounds.adjWeight G.Adj`, which is the birth-death step in which
a vertex is chosen with probability proportional to its fitness and its
offspring replaces a uniformly chosen out-neighbour. `fixationProb` averages
`BdDbMoran.fixationProbFrom` over the single-mutant starts; it is the
source's fixation probability on a digraph in which every vertex has an
out-neighbour, for `r > 0`.

Sources: Leslie Ann Goldberg, John Lapinskas and David Richerby, "Phase
transitions of the Moran process and algorithmic consequences", Random
Structures & Algorithms 56 (2020), 597-647,
https://doi.org/10.1002/rsa.20890; read in arXiv:1804.02293v4, whose numbering
the page uses: Theorem 3 of Section 1 and Theorems 60 and 61 of Section 7,
https://doi.org/10.48550/arXiv.1804.02293.
-/

namespace WantedExt.Biology.Ecology.DigraphMoranSuppressorWanted

open Finset Filter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fixation probability of a single mutant of fitness `r > 0` placed at
a uniformly random vertex of a digraph in which every vertex has an
out-neighbour. -/
noncomputable def fixationProb (G : Digraph V) [DecidableRel G.Adj] (r : ℝ) : ℝ :=
  (∑ v, Domains.Biology.Ecology.BdDbMoran.fixationProbFrom
    (Domains.Biology.Ecology.BdDbMoran.bdMatrix
      (Domains.Biology.Ecology.MoranAmplifierBounds.adjWeight G.Adj) r) {v}) /
    Fintype.card V

/-- The source's digraph `G_{k,a}` on `w₁, …, w_{ka}, v₁, …, v_k`: the
directed cycle `w₁ → ⋯ → w_{ka} → v_k → ⋯ → v₁ → w₁`, and an arc from each
`w` of the `i`-th block of `a` consecutive `w`s to `vᵢ`. -/
def suppressor (k a : ℕ) : Digraph (Fin (k * a) ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => (j : ℕ) = (i : ℕ) + 1
    | .inl i, .inr m => (m : ℕ) = (i : ℕ) / a
    | .inr m, .inl j => (m : ℕ) = 0 ∧ (j : ℕ) = 0
    | .inr m, .inr m' => (m : ℕ) = (m' : ℕ) + 1

instance (k a : ℕ) : DecidableRel (suppressor k a).Adj :=
  fun u v => by cases u <;> cases v <;> unfold suppressor <;> infer_instance

/-- **The suppressor family is strongly connected** (Goldberg, Lapinskas and
Richerby, Section 7). Every vertex of `G_{k,a}` reaches every other along the
arcs, for `k, a ≥ 1`.

The source asserts strong connectivity only of the class of its Theorem 3;
here it is immediate from the directed cycle through all `k (a + 1)`
vertices.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Section 7 (arXiv:1804.02293v4). -/
theorem_wanted suppressor_stronglyConnected (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (u v : Fin (k * a) ⊕ Fin k) :
    Relation.ReflTransGen (suppressor k a).Adj u v

/-- **An advantageous mutant does not sweep** (Goldberg, Lapinskas and
Richerby, Theorem 60). For `r > 1`, with blocks of `a = ⌈4r⌉` vertices and at
least two blocks, a mutant of fitness `r` fixates with probability at most
`72 r log₂(r + 1) / n`, where `n = k(a + 1)` is the number of vertices.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorem 60 (Section 7 of arXiv:1804.02293v4). -/
theorem_wanted fixationProb_suppressor_le (r : ℝ) (hr : 1 < r) (k : ℕ)
    (hk : 2 ≤ k) :
    fixationProb (suppressor k ⌈4 * r⌉₊) r ≤
      72 * r * Real.logb 2 (r + 1) / (k * (⌈4 * r⌉₊ + 1))

/-- **A disadvantageous mutant is not swept away** (Goldberg, Lapinskas and
Richerby, Theorem 61). For `r > 1`, with blocks of `a = ⌈4r⌉` vertices and
`k ≥ 7 + ⌈log₂(5r²)⌉` blocks, a mutant of fitness `1/r` fixates with
probability at least `1 / (n (9r)^(60 r²))`, where `n = k(a + 1)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorem 61 (Section 7 of arXiv:1804.02293v4). -/
theorem_wanted le_fixationProb_suppressor (r : ℝ) (hr : 1 < r) (k : ℕ)
    (hk : 7 + ⌈Real.logb 2 (5 * r ^ 2)⌉₊ ≤ k) :
    1 / ((k * (⌈4 * r⌉₊ + 1) : ℝ) * (9 * r) ^ (60 * r ^ 2)) ≤
      fixationProb (suppressor k ⌈4 * r⌉₊) (1 / r)

/-- **A block size with two-sided bounds, for each fitness** (from Goldberg,
Lapinskas and Richerby, Theorems 60 and 61). For every `r > 0` there are a
block size `a r ≥ 1` and a positive constant `C r` such that on every large
enough member of the family the fixation probability lies between
`1 / (C r · n)` and `C r / n`, where `n = k (a r + 1)`: the quantifiers are
`∀ r, ∃ a r, ∃ C r, ∃ K, ∀ k ≥ K`, so the block size and the constant may
depend on the fitness.

The source does not prove this form. It follows from Theorems 60 and 61 with
the monotonicity of the fixation probability in `r` and its neutral value
`1/n`. The source's Theorem 3 asserts one class of digraphs that works for
every `r` at once, which this statement does not. The two ingredients beyond
Theorems 60 and 61 are the monotonicity of the fixation probability in `r`
(Díaz, Goldberg, Richerby and Serna 2016, Corollary 7) and its neutral value
`f = 1/n` at `r = 1` (Díaz et al. 2014, Lemma 1).

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of
the Moran process and algorithmic consequences", Random Struct. Algorithms 56
(2020), 597-647, Theorems 60 and 61 (Section 7 of arXiv:1804.02293v4). -/
theorem_wanted exists_blockSize_fixationProb_bounds :
    ∃ (a : ℝ → ℕ) (C : ℝ → ℝ), (∀ r > 0, 1 ≤ a r) ∧ (∀ r > 0, 0 < C r) ∧
      ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K,
        1 / (C r * (k * (a r + 1) : ℝ)) ≤ fixationProb (suppressor k (a r)) r ∧
          fixationProb (suppressor k (a r)) r ≤ C r / (k * (a r + 1) : ℝ)

end WantedExt.Biology.Ecology.DigraphMoranSuppressorWanted
