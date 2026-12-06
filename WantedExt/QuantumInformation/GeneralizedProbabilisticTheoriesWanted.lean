/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Foundations.SinglePartyGPT

@[expose] public section

namespace MathlibExt.QuantumInformation.GeneralizedProbabilisticTheoriesWanted

open MathlibExt.QuantumInformation.Foundations
open scoped RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin (d + 1))

/-- Consistency of single-party generalized probabilistic theories is equivalent to
nonnegative effect pairings on every finite word of candidate transformations.
The finite generators preserve the unit pairing on the whole ambient space.
`IsSinglePartyGPT` supplies proper state and effect cones, nonnegative cross-pairings,
an interior unit effect, the normalized state slice and physical effect interval,
state affine dimension `d`, and full effect span; its effect pairings are probabilities.
`IsConsistentGPTTransformations` requires the closed convex hull of all word images
to form a GPT with the same effects. The reverse list product applies the first
letter first and includes the empty word. The existential refinement characterizes
consistency of the generating set alone, for the specified unit effect `u`.

Source: Serge Massar, "Undecidability of consistency of generalized probabilistic
theories", Physical Review A 114 (2026), 042201, https://doi.org/10.1103/42zl-6wmw;
arXiv:2603.07002v4, Sections II.A, II.B and IV.A. -/
public theorem_wanted consistency_iff_all_words
    (d : ℕ) (u : V[d]) (T : Finset (Module.End ℝ (V[d])))
    (h_normalization : ∀ A ∈ T, ∀ x : V[d], ⟪u, A x⟫ = ⟪u, x⟫) :
    (∀ (CS CE : ConvexCone ℝ (V[d])) (S E : Set (V[d])),
      IsSinglePartyGPT u CS CE S E →
        (IsConsistentGPTTransformations u CS CE S E T ↔
          ∀ e ∈ E, ∀ ω ∈ S, ∀ w : List (Module.End ℝ (V[d])),
            (∀ A ∈ w, A ∈ T) → 0 ≤ ⟪e, w.reverse.prod ω⟫)) ∧
    (HasConsistentGPTRealization u T ↔
      ∃ (CS CE : ConvexCone ℝ (V[d])) (S E : Set (V[d])),
        IsSinglePartyGPT u CS CE S E ∧
          ∀ e ∈ E, ∀ ω ∈ S, ∀ w : List (Module.End ℝ (V[d])),
            (∀ A ∈ w, A ∈ T) → 0 ≤ ⟪e, w.reverse.prod ω⟫)

end MathlibExt.QuantumInformation.GeneralizedProbabilisticTheoriesWanted
