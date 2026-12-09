/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.LocalTestWanted
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace IndependentRepetitionWanted

open LocalTestWanted

def independentRepetition {P Γ R Q : Type*}
    (T : LocalTest P Γ R Q) (k : ℕ) : LocalTest P Γ (Fin k → R) (Fin k × Q) where
  query := fun ri => T.query (ri.1 ri.2.1, ri.2.2)
  decision := fun r a => decide (∀ j : Fin k, T.decision (r j) (fun i => a (j, i)) = true)

/-- **Independent repetition multiplies acceptance probabilities.** Let `T` be a local test
with finite nonempty seed space `R` and finite query index space `Q`. For every natural number
`k`, its independent repetition has seeds `Fin k → R`, query indices `Fin k × Q`, and uses
`T`'s query and decision functions in each coordinate, accepting exactly when all coordinates
accept. For every proof `π`, its uniform acceptance probability is `T.acceptanceProb π ^ k`.
Perfect completeness is preserved, and any soundness bound `1 - ε`, with `0 ≤ ε ≤ 1`, becomes
`(1 - ε) ^ k`. More precisely, these implications hold for every designated set of complete
proofs and every designated set of soundness-tested proofs. The query trace has `k * |Q|`
entries, counting repeated positions, and uniform seed Shannon information in bits is multiplied
by `k`. The case `k = 0` uses the singleton empty tuple and accepts vacuously.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), §18.1 (web
edition p. 348), for the soundness bound $1/2 \to 2^{-k}$ under independent repetition; the exact
fixed-proof probability equality and the entropy identity are as stated in the declaration. -/
theorem_wanted independent_repetition_wanted :
    ∀ {P Γ R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
      (T : LocalTest P Γ R Q) (k : ℕ),
      (∀ (π : P → Γ) (r : Fin k → R),
        (independentRepetition T k).passes π r ↔ ∀ j : Fin k, T.passes π (r j)) ∧
      (∀ π : P → Γ,
        (independentRepetition T k).acceptanceProb π = T.acceptanceProb π ^ k) ∧
      (∀ (completeProofs : Set (P → Γ)),
        (∀ π ∈ completeProofs, T.acceptanceProb π = 1) →
          ∀ π ∈ completeProofs, (independentRepetition T k).acceptanceProb π = 1) ∧
      (∀ (soundnessProofs : Set (P → Γ)) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
        (∀ π ∈ soundnessProofs, T.acceptanceProb π ≤ 1 - ε) →
          ∀ π ∈ soundnessProofs,
            (independentRepetition T k).acceptanceProb π ≤ (1 - ε) ^ k) ∧
      (∀ r : Fin k → R,
        ((independentRepetition T k).queryTrace r).length = k * Fintype.card Q) ∧
      uniformSeedInformation (Fin k → R) = (k : ℝ) * uniformSeedInformation R

end IndependentRepetitionWanted
