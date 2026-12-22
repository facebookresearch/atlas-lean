/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators

/-!
# Independent repetition of local tests

`IndependentRepetitionWanted.independentRepetition` runs a local test in each coordinate and
accepts when all coordinates accept.

## Main results

`IndependentRepetitionWanted.independent_repetition_wanted` proves the coordinate acceptance
criterion, the exact acceptance probability, preservation of perfect completeness, amplification
of soundness bounds, the query count, and the uniform seed information identity. The private
lemmas `IndependentRepetitionWanted.acceptanceProb_eq_card`,
`IndependentRepetitionWanted.repetition_acceptanceProb`, and
`IndependentRepetitionWanted.uniformSeedInformation_eq_logb` count accepting tuples and express
uniform seed information as the logarithm of the seed cardinality.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), §18.1 (web
edition p. 348), for the soundness bound $1/2 \to 2^{-k}$ under independent repetition; the exact
fixed-proof probability equality and the entropy identity are as stated in the declaration.
-/

@[expose] public section

namespace IndependentRepetitionWanted

open LocalTestWanted

def independentRepetition {P Γ R Q : Type*}
    (T : LocalTest P Γ R Q) (k : ℕ) : LocalTest P Γ (Fin k → R) (Fin k × Q) where
  query := fun ri => T.query (ri.1 ri.2.1, ri.2.2)
  decision := fun r a => decide (∀ j : Fin k, T.decision (r j) (fun i => a (j, i)) = true)

open scoped Classical in
private lemma acceptanceProb_eq_card {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (π : P → Γ) :
    T.acceptanceProb π =
      ((Finset.univ.filter (T.passes π)).card : ℝ) / Fintype.card R := by
  simp [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div]

open scoped Classical in
private lemma repetition_acceptanceProb {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (k : ℕ) (π : P → Γ) :
    (independentRepetition T k).acceptanceProb π = T.acceptanceProb π ^ k := by
  have h : Finset.univ.filter ((independentRepetition T k).passes π) =
      Fintype.piFinset (fun _ : Fin k => Finset.univ.filter (T.passes π)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    simp [LocalTest.passes, independentRepetition]
  rw [acceptanceProb_eq_card, h, Fintype.card_piFinset_const, Fintype.card_pi_const,
    acceptanceProb_eq_card]
  simp [Nat.cast_pow, div_pow]

private lemma uniformSeedInformation_eq_logb (R : Type*) [Fintype R] [Nonempty R] :
    uniformSeedInformation R = Real.logb 2 (Fintype.card R) := by
  have h : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformSeedInformation, MeasureTheory.Measure.uniformOfFinset_apply_singleton,
    Real.logb_inv, h]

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
public theorem independent_repetition_wanted :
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
    := by
  intro P Γ R Q _ _ _ T k
  have hprob := repetition_acceptanceProb T k
  refine ⟨?_, hprob, ?_, ?_, ?_, ?_⟩
  · intro π r
    simp [LocalTest.passes, independentRepetition]
  · intro completeProofs h π hπ
    simp [hprob, h π hπ]
  · intro soundnessProofs ε _ _ h π hπ
    rw [hprob]
    apply pow_le_pow_left₀ _ (h π hπ)
    exact ENNReal.toReal_nonneg
  · intro r
    simp [LocalTest.queryTrace, Fintype.card_prod]
  · rw [uniformSeedInformation_eq_logb, uniformSeedInformation_eq_logb,
      Fintype.card_pi_const, Nat.cast_pow, Real.logb_pow]

end IndependentRepetitionWanted
