/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace MathlibExt.Geometry.NormalizedFrechetEmbeddingWanted

/-- **Normalized Fréchet embedding.** For a finite metric space `X` with
`Fintype.card X = n` and `2 ≤ n`, and a family `S : Fin m → Set X` with `1 ≤ m`,
supply a map `Φ : X → EuclideanSpace ℝ (Fin m)` whose coordinates satisfy
`Φ x j = Metric.infDist x (S j) / Real.sqrt (m : ℝ)` for every `x` and `j`.
Here `Metric.infDist x (S j)` is the minimum of `dist x y` over `y ∈ S j` when
`S j` is nonempty, and is zero when `S j` is empty. The indices `Fin m` label
the subsets `S₁, …, Sₘ`.

Sources: J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*,
Israel J. Math. 52(1–2) (1985), 46–52, https://doi.org/10.1007/bf02776078;
J. Matoušek, *Lectures on Discrete Geometry*, Ch. 15, §15.7,
https://doi.org/10.1007/978-1-4613-0039-7. -/
def_wanted normalizedFrechetEmbedding (X : Type*) [MetricSpace X] [Fintype X]
    (n m : ℕ) (hcard : Fintype.card X = n) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (S : Fin m → Set X) :
    { Φ : X → EuclideanSpace ℝ (Fin m) //
      ∀ (x : X) (j : Fin m), Φ x j = Metric.infDist x (S j) / Real.sqrt (m : ℝ) }

end MathlibExt.Geometry.NormalizedFrechetEmbeddingWanted
