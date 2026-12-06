/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.PanGenomeCurves

/-! # Effect of one recorded presence on rarefied pan and core counts -/

@[expose] public section

namespace WantedExt.Biology.RecordedPresenceEffectWanted

open Domains.Biology.Omics.PanGenomeCurves Finset
open scoped BigOperators

/-- Changing exactly one absent entry `(g₀, f₀)` to present increases the expected observed
pan-genome size by `C(N - d - 1, k - 1) / C(N, k)` and the expected observed core-genome size
by `C(d, k - 1) / C(N, k)`, where `N = Fintype.card G`, `d` is the old frequency of `f₀`, and
`1 ≤ k ≤ N`. Both expectations average over the same uniformly sampled `k`-element row sets.
The absent entry implies `N ≥ 1` and `d < N`; families absent from every row are allowed.

For either count to increase, the changed row must be selected. Every other selected row
must lack the family for the pan count to increase, and must contain it for the core count
to increase. Binomial coefficients vanish outside their range. These are sensitivity
identities, not probabilities of recording errors.

Sources: Colwell et al. (2012), sample-based rarefaction, Equation (17),
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf;
Penn State STAT 414, Lesson 7, Definition 7.4 (hypergeometric endpoints),
https://online.stat.psu.edu/stat414/Lesson07;
Grassl and Levin, More Discrete Mathematics via Graph Theory, §2.2, "Proofs in
Combinatorics" (Pascal recurrence), https://discrete.openmathbooks.org/more/mdm/sec_basic-proofs.html. -/
public theorem_wanted expect_pan_core_single_presence {G F : Type*} [Fintype G] [Fintype F]
    (R R' : G → F → Prop) [DecidableRel R] [DecidableRel R'] (g₀ : G) (f₀ : F) (d k : ℕ)
    (hd : sizeCurves.frequency R f₀ = d) (habsent : ¬R g₀ f₀)
    (hchange : ∀ g f, R' g f ↔ R g f ∨ (g = g₀ ∧ f = f₀))
    (hk₁ : 1 ≤ k) (hkN : k ≤ Fintype.card G) :
    (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.pan R' A : ℝ)) -
        (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.pan R A : ℝ)) =
      ((Fintype.card G - d - 1).choose (k - 1) : ℝ) / (Fintype.card G).choose k ∧
    (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.core R' A : ℝ)) -
        (𝔼 A ∈ powersetCard k (univ : Finset G), (sizeCurves.core R A : ℝ)) =
      (d.choose (k - 1) : ℝ) / (Fintype.card G).choose k

end WantedExt.Biology.RecordedPresenceEffectWanted
