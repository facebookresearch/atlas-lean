/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.StochasticFarrisReconstruction

/-!
# Locus requirements for species-tree recovery without a molecular clock

The theorems concern the stated MSC–JC law and the two-stage stochastic Farris estimator,
not an oracle that sees true gene trees or species heights. Constants may depend on the
fixed bounds, the number of sampled species and the exponent in the site-length condition.

Source: G. Dasarathy, E. Mossel, R. Nowak and S. Roch, *Coalescent-based species tree
estimation: a stochastic Farris transform*, arXiv:1707.04300v1, Theorem 1 and Proposition 3.
-/

public section

open Set
open Domains.Biology.Phylogenetics.StochasticFarris

namespace WantedExt.Biology.Phylogenetics.StochasticFarris

/-- Fix `n ≥ 3`, the mutation-rate and terminal-length bounds, a positive internal-length
upper bound `g`, and an exponent `C > 0`. For sufficiently small internal-length lower bound
`f > 0`, and sample sizes `k` and `m` above the paper's bounds, the stochastic Farris estimator
recovers the fixed rooted triple with probability at least `19/20`. The notation `≳` is
expanded into positive constants times nonnegative powers of `log(f⁻¹)` multiplying
`f^(-C)` and `max(f⁻¹, 1 / (sqrt(k) f²))`, respectively. The partition and quantile constant
can be chosen before the species phylogeny and the observations.

Source: Dasarathy, Mossel, Nowak and Roch, arXiv:1707.04300v1, Theorem 1, §2.2. -/
theorem_wanted recovery_with_polylogarithmic_locus_bound (n : ℕ) (hn : 3 ≤ n)
    (μmin μmax fLeaf gLeaf g C : ℝ)
    (hμ : 0 < μmin ∧ μmin < μmax) (hleaf : fLeaf < gLeaf)
    (hg : 0 < g) (hC : 0 < C) :
    ∃ (f₀ A B p q c : ℝ), 0 < f₀ ∧ f₀ < 1 ∧ f₀ ≤ g ∧
      0 < A ∧ 0 < B ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < c ∧
      ∀ f ∈ Ioo 0 f₀, ∀ m k : ℕ,
        A * Real.rpow (Real.log (f⁻¹)) p * Real.rpow f (-C) ≤ (k : ℝ) →
        B * Real.rpow (Real.log (f⁻¹)) q * max f⁻¹ (1 / (Real.sqrt k * f ^ 2)) ≤ (m : ℝ) →
        ∃ G : LocusGroups m, G.Partition ∧
          ∀ (S : SpeciesPhylogeny n) (pick : Fin 3 ↪ Fin n),
            S.Admissible μmin μmax fLeaf gLeaf f g →
              19 / 20 ≤ reconstructionSuccess (k := k) S pick G c

/-- Fix `n ≥ 3`, the mutation-rate and terminal-length bounds, and `g > 0`. For a failure
probability `ε ∈ (0,1)` and exponent `C > 0`, choose positive constants `K` and `c` depending
on these fixed data. If `0 < f < g` and `m,k ≥ 2`, set
`a = max(log(m)/m, sqrt(log(k))/sqrt(k))` and `p = 3/4 * (1 - exp(-f))`. The four groups
`R₁,R₂,Q₁,Q₂` must have sizes at least `K log(ε⁻¹)`, `K max(1, log(k)/(kf²)) log(ε⁻¹)`,
`K a⁻¹ log(ε⁻¹)`, and `K f⁻² (a+f) log(ε⁻¹)`, respectively. It suffices that `k` is at least
the maximum of `K log(|R₂|/ε)` and `K (sqrt(log(k))/f)^C`, and `m ≥ K p⁻¹ log(p⁻¹)`.
The success probability is then at least `1 - ε`. The extra bound on `m` is not printed in
Proposition 3, but is used via Proposition 8 in its proof (through Proposition 9).

Source: Dasarathy, Mossel, Nowak and Roch, arXiv:1707.04300v1, Proposition 3 and its proof in
Appendix C, and Propositions 8–9. -/
theorem_wanted recovery_with_four_locus_groups (n : ℕ) (hn : 3 ≤ n)
    (μmin μmax fLeaf gLeaf g C ε : ℝ)
    (hμ : 0 < μmin ∧ μmin < μmax) (hleaf : fLeaf < gLeaf)
    (hg : 0 < g) (hC : 0 < C) (hε : ε ∈ Ioo 0 1) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ f ∈ Ioo 0 g,
      ∀ (m k : ℕ) (G : LocusGroups m), G.Partition →
        2 ≤ m → 2 ≤ k →
        let a := quantileScale m k
        let p := (3 / 4 : ℝ) * (1 - Real.exp (-f))
        let L := Real.log (ε⁻¹)
        K * (p⁻¹ * Real.log p⁻¹) ≤ (m : ℝ) →
        K * L ≤ (G.r₁.card : ℝ) →
        K * max 1 (Real.log k / ((k : ℝ) * f ^ 2)) * L ≤ (G.r₂.card : ℝ) →
        K * a⁻¹ * L ≤ (G.q₁.card : ℝ) →
        K * (f ^ 2)⁻¹ * (a + f) * L ≤ (G.q₂.card : ℝ) →
        max (K * Real.log ((G.r₂.card : ℝ) / ε))
          (K * Real.rpow (Real.sqrt (Real.log k) / f) C) ≤ (k : ℝ) →
        ∀ (S : SpeciesPhylogeny n) (pick : Fin 3 ↪ Fin n),
          S.Admissible μmin μmax fLeaf gLeaf f g →
            1 - ε ≤ reconstructionSuccess (k := k) S pick G c

end WantedExt.Biology.Phylogenetics.StochasticFarris
