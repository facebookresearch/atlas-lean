/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Data.Fintype.Sum

@[expose] public section

open Matrix
open MathlibExt.Combinatorics

namespace MathlibExt.GraphTheory.BalancedReplacementProductWanted

/-- **Balanced replacement product of rotation maps.** Given `G` on `V` with labels `K` and
`H` on `K` with labels `L`, there is a rotation map `P` on `V × K` with labels `L ⊕ L`.
The first label copy follows `H` within a cloud, including its return label; the second follows
`G.rot` and retains its label, giving one copy of each outer edge per element of `L`.
For finite labels its degree is `2 * |L|`; for finite vertex and label types and nonempty `L`,
its normalized walk is half the cloudwise `H`-walk plus half pullback along `G.rot`.
Finiteness permits adjacency matrices and nonemptiness ensures positive normalization degree;
neither is required for the rotation map itself.

Sources: O. Reingold, S. Vadhan and A. Wigderson, *Entropy Waves, the Zig-Zag Graph Product, and
New Constant-Degree Expanders*, Annals of Mathematics 155 (2002), Definition 6.6 and the walk
identity in the proof of Theorem 6.7; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press (2009), the balanced replacement product. -/
public theorem_wanted balancedReplacement_exists (V K L : Type*)
    (G : RotationMap V K) (H : RotationMap K L) :
    ∃ P : RotationMap (V × K) (L ⊕ L),
      (∀ (v : V) (k : K) (i : L),
        P.rot ((v, k), Sum.inl i) =
          ((v, (H.rot (k, i)).1), Sum.inl (H.rot (k, i)).2)) ∧
      (∀ (p : V × K) (i : L), P.rot (p, Sum.inr i) = (G.rot p, Sum.inr i)) ∧
      (∀ [Fintype L], Fintype.card (L ⊕ L) = 2 * Fintype.card L) ∧
      (∀ [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K],
        P.adjMatrix *ᵥ (1 : V × K → ℝ) =
          (2 * Fintype.card L : ℝ) • (1 : V × K → ℝ)) ∧
      (∀ [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K] [Nonempty L]
          (f : V × K → ℝ) (v : V) (k : K),
        ((P.adjMatrix *ᵥ f) (v, k)) / (Fintype.card (L ⊕ L) : ℝ) =
          (((H.adjMatrix *ᵥ fun k' => f (v, k')) k) / (Fintype.card L : ℝ) +
            f (G.rot (v, k))) / 2)

end MathlibExt.GraphTheory.BalancedReplacementProductWanted
