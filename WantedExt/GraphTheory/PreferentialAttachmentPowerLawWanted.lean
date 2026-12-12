/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.PreferentialAttachment
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Power-law degree tail of preferential attachment

In the Bollobás–Riordan–Spencer–Tusnády preferential attachment process, the
empirical degree frequencies concentrate around the exact power-law limit,
uniformly over all degrees in a growing polynomial range.
-/

namespace WantedExt.GraphTheory.PreferentialAttachmentPowerLawWanted

open MathlibExt.GraphTheory.BarabasiAlbertWanted

private noncomputable def paLimitProb (m k : ℕ) : ℝ :=
  2 * (m : ℝ) * ((m : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))

private noncomputable def paDegreeFrac {m t : ℕ} (s : PASnapshot m (t + 1)) (k : ℕ) : ℝ :=
  ((Finset.univ.filter (fun v => paDegree s v = k)).card : ℝ) / ((t : ℝ) + 1)

/-- **Power-law degree tail of preferential attachment.** In the
Bollobás–Riordan–Spencer–Tusnády preferential attachment process `G_m⁽ᵗ⁺¹⁾` with fixed
`m ≥ 1`, for every `ε > 0` the probability that every degree `k` with
`m ≤ k ≤ m + (t + 1) ^ (1/15)` simultaneously satisfies
`(1 - ε) * p_k ≤ N_k(t + 1) / (t + 1) ≤ (1 + ε) * p_k` tends to `1` as `t → ∞`, where
`p_k = 2m(m+1) / (k(k+1)(k+2))`. In particular, for each fixed `k ≥ m` the fraction of
vertices of degree `k` converges in probability to `p_k`, and `k ^ 3 * p_k → 2m(m+1)`
as `k → ∞`, i.e. the tail is `2m(m+1)k⁻³`. Lean's index `t` gives graphs with `t + 1`
vertices, so `t → ∞` is the page's limit; both the empirical fractions and the degree
window use the vertex count `t + 1`. Degrees count endpoint incidences via `paDegree`;
the law is `barabasiAlbert`.

Sources: B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, "The degree sequence of a
scale-free random graph process", _Random Structures & Algorithms_ 18 (2001), no. 3,
279–290, Theorem 1, https://doi.org/10.1002/rsa.1009; R. van der Hofstad, _Random Graphs
and Complex Networks, Volume 1_, Cambridge University Press, 2017, Chapter 8,
https://doi.org/10.1017/9781316779422. -/
public theorem_wanted preferentialAttachmentPowerLawTail (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (hk : m ≤ k) :
  (∀ ε : ℝ, 0 < ε →
    Filter.Tendsto
      (fun t => (((barabasiAlbert m hm).val t).toMeasure
        {s | ∀ j : ℕ, m ≤ j → (j : ℝ) ≤ (m : ℝ) + ((t : ℝ) + 1) ^ (1/15 : ℝ) →
          (1 - ε) * paLimitProb m j ≤ paDegreeFrac s j ∧
            paDegreeFrac s j ≤ (1 + ε) * paLimitProb m j}).toReal)
      Filter.atTop (nhds 1))
  ∧ (∀ ε : ℝ, 0 < ε →
    Filter.Tendsto
      (fun t => (((barabasiAlbert m hm).val t).toMeasure
        {s | |paDegreeFrac s k - paLimitProb m k| > ε}).toReal)
      Filter.atTop (nhds 0))
  ∧ Filter.Tendsto (fun j : ℕ => paLimitProb m j * (j : ℝ) ^ 3)
      Filter.atTop (nhds (2 * (m : ℝ) * ((m : ℝ) + 1)))

end WantedExt.GraphTheory.PreferentialAttachmentPowerLawWanted
