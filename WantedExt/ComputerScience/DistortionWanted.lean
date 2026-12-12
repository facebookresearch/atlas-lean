/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace MetricEmbedding

open scoped ENNReal

/-- An injective metric map has distortion at most `D` if `D ≥ 1` and a positive
scale bounds all image distances between `r` and `D * r` times the source distances.
See Linial, London and Rabinovich, *The geometry of graphs and some of its algorithmic
applications*, Combinatorica 15 (1995). -/
def distortionAtMost {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (D : ℝ) : Prop :=
  Function.Injective f ∧ 1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧ ∀ x y : X,
    r * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * r * dist x y

/-- **Metric distortion and Euclidean dimension reduction.** The optimal distortion
`c_Y(X)` is the infimum of the admissible distortions of maps from `X` to `Y`.
It takes values in the extended nonnegative reals, with value `∞` when no such map exists.
For every finite set `S ⊆ ℝ^d` and `0 < ε < 1`, `m d S ε` is the least target dimension
admitting a map that preserves every squared Euclidean distance within factors `1 ± ε`.
For each feasible cardinality `n`, `M n d ε` is the maximum of these least dimensions over
all sets of cardinality `n`. Feasibility explicitly excludes an empty family of sets,
as can occur when `d = 0`; empty sets and target dimension zero are otherwise allowed.

Sources: William B. Johnson and Joram Lindenstrauss, *Extensions of Lipschitz mappings
into a Hilbert space*, Contemp. Math. 26 (1984); Kasper Green Larsen and Jelani Nelson,
*Optimality of the Johnson-Lindenstrauss Lemma*, FOCS (2017), arXiv:1609.02094;
Nathan Linial, Eran London and Yuri Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, Combinatorica 15 (1995). -/
def_wanted distortionAndDimensionReduction (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    { c : ℝ≥0∞ // c = sInf { δ : ℝ≥0∞ |
        ∃ (D : ℝ) (f : X → Y), distortionAtMost f D ∧ δ = ENNReal.ofReal D } } ×
    Σ m : (∀ d : ℕ, Finset (EuclideanSpace ℝ (Fin d)) → ℝ → ℕ),
    { M : ℕ → ℕ → ℝ → ℕ //
        (∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
            (_hεpos : 0 < ε) (_hεlt : ε < 1),
          IsLeast { k : ℕ | ∃ f : S → EuclideanSpace ℝ (Fin k),
            ∀ x y : S,
              (1 - ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 ≤ ‖f x - f y‖ ^ 2 ∧
                ‖f x - f y‖ ^ 2 ≤
                  (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 }
            (m d S ε)) ∧
        ∀ (n d : ℕ) (ε : ℝ)
            (_hfeasible : ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n)
            (_hεpos : 0 < ε) (_hεlt : ε < 1),
          IsGreatest { k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
            S.card = n ∧ k = m d S ε } (M n d ε) }

end MetricEmbedding
