/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Total biomass bound in homogeneous flow stream networks

The bidirectional edge support is represented by a simple graph. Movement rates depend
on whether the destination is one level upstream or downstream.
-/

@[expose] public section

namespace WantedExt.Biology.TotalBiomassBoundWanted

open scoped BigOperators

/-- **Total biomass bound in homogeneous flow stream networks.** On a finite, nonempty
node set, let every natural-number level up to the maximum be attained, with edges only
between adjacent levels. Each adjacency of `G` represents both directed edges, and
`L j i` is the movement rate from `i` to `j`: `d + q` downstream, `d` upstream, and zero
off the edge support. Diagonal entries are the negative sums of outgoing rates, so
columns sum to zero. Connectivity of the bidirectional support, together with `d, q > 0`,
expresses irreducibility of the connection matrix.

The positive vector `v i = ((d + q) / d) ^ f i` satisfies `L.mulVec v = 0`, and every
positive null vector of `L` is a positive scalar multiple of `v`.

With nonnegative growth rates of positive total and common carrying capacity `k > 0`,
every positive equilibrium has total biomass at most `k * ∑ i, (1 + q / d) ^ f i`.
If growth vanishes at every positive-level node, the equilibrium is
`u i = k * ((d + q) / d) ^ f i` and the bound is attained.

Finiteness and nonemptiness make explicit the source's finite patch network.

Source: Tung D. Nguyen, Yixiang Wu, Tingting Tang, Amy Veprauskas, Ying Zhou,
Behzad Djafari Rouhani and Zhisheng Shuai, "Impact of resource distributions on the
competition of species in stream environment", Journal of Mathematical Biology 87
(2023), 62, https://doi.org/10.1007/s00285-023-01978-6. Numbering as in arXiv:2306.05555:
Definitions 4.1 and 4.2, Lemma 4.3 and Theorem 4.4. -/
theorem_wanted total_biomass_bound (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (f : V → ℕ)
    (hlevels : ∀ (i : V) (m : ℕ), m ≤ f i → ∃ j : V, f j = m)
    (hadjacent : ∀ i j : V, G.Adj i j → f i + 1 = f j ∨ f j + 1 = f i)
    (hconnected : G.Connected) (L : Matrix V V ℝ) (d q : ℝ)
    (hd : 0 < d) (hq : 0 < q)
    (hdownstream : ∀ i j : V, G.Adj i j → f j = f i + 1 → L j i = d + q)
    (hupstream : ∀ i j : V, G.Adj i j → f i = f j + 1 → L j i = d)
    (hmissing : ∀ i j : V, i ≠ j → ¬ G.Adj i j → L j i = 0)
    (hdiagonal : ∀ i : V, L i i = -∑ j ∈ Finset.univ.erase i, L j i) :
    (L.mulVec (fun i => ((d + q) / d) ^ f i) = 0 ∧
      ∀ w : V → ℝ, L.mulVec w = 0 → (∀ i : V, 0 < w i) →
        ∃ c : ℝ, 0 < c ∧ w = c • (fun i => ((d + q) / d) ^ f i)) ∧
      (∀ (k : ℝ) (hk : 0 < k)
        (r : V → ℝ) (rTotal : ℝ) (hr : ∀ i : V, 0 ≤ r i)
        (hrTotal : 0 < rTotal) (hrsum : ∑ i, r i = rTotal)
        (u : V → ℝ) (hu : ∀ i : V, 0 < u i)
        (hequilibrium : ∀ i : V,
          (L.mulVec u) i + r i * u i * (1 - u i / k) = 0),
        (∑ i, u i ≤ k * ∑ i, (1 + q / d) ^ f i) ∧
          ((∀ i : V, 0 < f i → r i = 0) →
            (∀ i : V, u i = k * ((d + q) / d) ^ f i) ∧
              ∑ i, u i = k * ∑ i, (1 + q / d) ^ f i))

end WantedExt.Biology.TotalBiomassBoundWanted
