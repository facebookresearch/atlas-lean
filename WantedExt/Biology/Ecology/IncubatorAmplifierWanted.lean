/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Upper bounds on the extinction probability of incubators

Fix `r > 1`. In the Moran process with mutant fitness `r` on a graph `G` with `n` vertices and
`m` edges, started from one mutant at a uniformly random vertex, the mutants go extinct with
probability `ℓ_r(G)` (`Domains.Biology.Ecology.MoranAmplifierBounds.moranExtinctionProb`).
Every connected graph has `ℓ_r(G) ≥ n / (288 r² m)` and `ℓ_r(G) > 1 / (42 r^{4/3} n^{1/3})`
(`Domains.Biology.Ecology.MoranAmplifierBounds.moranExtinctionProb_lower_bounds`). Goldberg,
Lapinskas, Lengler, Meier, Panagiotou and Pfister show that the incubators of
`Domains.Biology.Ecology.MoranIncubators` attain both bounds up to constant factors:
* a connected incubator with a large enough branching factor has
  `ℓ_r(G) ≤ 2¹⁴ r n / ((r - 1)² m)`;
* a dense incubator, with branching factor `⌊√k⌋` at a large enough perfect square `k`, has
  `ℓ_r(G) ≤ 71 / (r (r - 1)² n)^{1/3}`.

These two statements remain wanted. Their proofs, in Section 4 of the source, bound the
extinction probability through a coupling of the Moran process on an incubator with a series of
auxiliary processes. Proved here are the definitions, the counts of vertices and edges of an
incubator (`Domains.Biology.Ecology.MoranIncubators.card_edgeFinset_div_card_bounds`), and the
existence and connectedness of dense incubators
(`Domains.Biology.Ecology.MoranIncubators.isIncubator_denseGraph_and_connected`). With the second
statement, these give an infinite family of connected graphs with `ℓ_r(G) = O(n^{-1/3})`, and with
the first, connected incubators with `ℓ_r(G) = Θ(n / m)` at every edge density.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Theorems 2 and 6 and Section 4.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MoranAmplifierBounds
public import Domains.Biology.Ecology.MoranIncubators

@[expose] public section

namespace WantedExt.Biology.Ecology.IncubatorAmplifierWanted

open Domains.Biology.Ecology.MoranAmplifierBounds (moranExtinctionProb)
open Domains.Biology.Ecology.MoranIncubators (IsIncubator)

universe u

/-- **Incubators amplify selection at every edge density.** Let `r > 1`. There is a natural
number `b₀` such that the following holds for every function `b` from the natural numbers to the
natural numbers with `b(k) ≤ √k`, that is `b(k)² ≤ k`, for all `k`. Every connected incubator `G`
with branching factor `b` and a parameter `k` with `b(k) ≥ b₀` (`IsIncubator`), with `n` vertices
and `m` edges, has `ℓ_r(G) ≤ 2¹⁴ r n / ((r - 1)² m)`. Here `ℓ_r(G)` is the extinction probability of
the Moran process with mutant fitness `r` on `G`, started from one mutant at a uniformly random
vertex (`moranExtinctionProb`).

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Theorem 6, under the standing
assumption of §1 that the graph is connected. -/
public theorem_wanted moranExtinctionProb_le_of_isIncubator {r : ℝ} (hr : 1 < r) :
    ∃ b₀ : ℕ, ∀ b : ℕ → ℕ, (∀ k, b k ^ 2 ≤ k) →
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k : ℕ), G.Connected → IsIncubator r b G k → b₀ ≤ b k →
          moranExtinctionProb G.Adj r ≤
            2 ^ 14 * r * Fintype.card V / ((r - 1) ^ 2 * G.edgeFinset.card)

/-- **Dense incubators have extinction probability `O(n^{-1/3})`.** Let `r > 1` and let the
branching factor be `b(k) = ⌊√k⌋`. There is a natural number `b₀` such that every incubator `G`
with branching factor `b` and a parameter `k` that is a perfect square with `b(k) ≥ b₀`
(`IsIncubator`), with `n` vertices, has `ℓ_r(G) ≤ 71 / (r (r - 1)² n)^{1/3}`. Here `ℓ_r(G)` is
the extinction probability of the Moran process with mutant fitness `r` on `G`, started from one
mutant at a uniformly random vertex (`moranExtinctionProb`).

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Theorem 2, for the family `D_r` of
its proof. -/
public theorem_wanted moranExtinctionProb_le_of_dense {r : ℝ} (hr : 1 < r) :
    ∃ b₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k : ℕ), IsIncubator r Nat.sqrt G k → Nat.sqrt k ^ 2 = k →
        b₀ ≤ Nat.sqrt k →
          moranExtinctionProb G.Adj r ≤
            71 / (r * (r - 1) ^ 2 * Fintype.card V) ^ ((1 : ℝ) / 3)

end WantedExt.Biology.Ecology.IncubatorAmplifierWanted
