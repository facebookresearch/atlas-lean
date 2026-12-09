/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Averaging
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

/-!
# Two-prover one-round games and their classical value

The referee samples a pair of questions from a joint law. Each prover sees only their own
question. If both answer types are nonempty, the value is an attained maximum over pairs of
deterministic answer functions; sampling such a pair independently of the questions cannot
raise this maximum. If either answer type is empty, there is no deterministic strategy pair
and the value is not defined.

## References

* Thomas Holenstein, *Parallel Repetition: Simplifications and the No-Signaling Case*,
  Theory of Computing 5 (2009), pp. 141–172, Definition 2.2 and equation (2.5).
-/

@[expose] public section

namespace Cslib.Complexity.PCP

open Cslib.Crypto.Framework (winProb)

/-- **Two-prover one-round game.** The question types `X` and `Y` and answer types `A` and `B`
are finite. The referee draws `(x, y)` from `questionLaw`, gives `x` only to Alice and `y` only to
Bob, and accepts answers `a, b` when `accept x y a b` is true (Holenstein, Definition 2.2). -/
structure TwoProverGame (X Y A B : Type*) [Finite X] [Finite Y] [Finite A] [Finite B] where
  /-- The joint distribution of the two questions; the questions need not be independent. -/
  questionLaw : PMF (X × Y)
  /-- The Boolean referee predicate on both questions and both answers. -/
  accept : X → Y → A → B → Bool

namespace TwoProverGame

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B] (G : TwoProverGame X Y A B)

/-- **Deterministic success probability.** The strategy pair `σ` supplies Alice's function
`X → A` and Bob's function `Y → B`. Its score is the probability of acceptance under the joint
question law (Holenstein, Definition 2.2). -/
noncomputable def successProb (σ : (X → A) × (Y → B)) : ℝ :=
  winProb (G.questionLaw.map fun q => G.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2))

/-- **Success probability for a fixed question pair.** If the joint law is a point mass, the
strategy scores one or zero according to the referee's predicate on that pair. -/
theorem successProb_of_questionLaw_eq_pure (σ : (X → A) × (Y → B)) (q : X × Y)
    (h : G.questionLaw = PMF.pure q) :
    G.successProb σ = if G.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2) then 1 else 0 := by
  rw [successProb, h, PMF.pure_map, Cslib.Crypto.Framework.winProb_pure]

/-- **Classical value.** For finite question types and finite nonempty answer types, this is the
maximum success probability over all deterministic strategy pairs. In particular it is
attained by some pair (Holenstein, Definition 2.2). -/
noncomputable def value [Nonempty A] [Nonempty B] : ℝ := by
  letI := Fintype.ofFinite ((X → A) × (Y → B))
  exact (Finset.univ.image G.successProb).max' (Finset.univ_nonempty.image _)

/-- **Attained deterministic maximum.** The value is a score of an actual pair of local
answer functions, and bounds the scores of all such pairs. -/
theorem isGreatest_successProb [Nonempty A] [Nonempty B] :
    IsGreatest (Set.range G.successProb) G.value := by
  let _ := Fintype.ofFinite ((X → A) × (Y → B))
  have hmem (r : ℝ) : r ∈ Finset.univ.image G.successProb ↔ r ∈ Set.range G.successProb := by
    simp
  unfold value
  exact ⟨(hmem _).mp (Finset.max'_mem _ _),
    fun r hr => Finset.le_max' _ r ((hmem _).mpr hr)⟩

/-- **Shared randomness does not increase the value.** For finite question and finite nonempty
answer types, the greatest success probability over all distributions on deterministic strategy
pairs, drawn independently of the questions, is the classical value. Such a distribution averages
deterministic scores, and a point mass at an optimizer achieves the maximum (Holenstein,
equation (2.5)). -/
theorem isGreatest_shared_randomness [Nonempty A] [Nonempty B] :
    IsGreatest (Set.range fun ρ : PMF ((X → A) × (Y → B)) =>
      winProb (ρ.bind fun σ =>
        G.questionLaw.map fun q => G.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2))) G.value := by
  obtain ⟨⟨σ, hσ⟩, hmax⟩ := G.isGreatest_successProb
  let outcome (τ : (X → A) × (Y → B)) :=
    G.questionLaw.map fun q => G.accept q.1 q.2 (τ.1 q.1) (τ.2 q.2)
  have hwin (τ) : winProb (outcome τ) = G.successProb τ := rfl
  refine ⟨⟨PMF.pure σ, ?_⟩, ?_⟩
  · change winProb ((PMF.pure σ).bind outcome) = G.value
    rw [PMF.pure_bind, hwin, hσ]
  · rintro _ ⟨ρ, rfl⟩
    change winProb (ρ.bind outcome) ≤ G.value
    rw [← hσ, ← hwin σ, ← PMF.bind_const ρ (outcome σ)]
    simpa only [add_zero] using
      Cslib.Crypto.Framework.winProb_bind_le ρ outcome (fun _ => outcome σ) le_rfl
        (fun τ _ => by simpa only [hwin, hσ, add_zero] using hmax (Set.mem_range_self τ))

/-- **Two-prover one-round game value.** For finite question types and finite nonempty answer
types, the classical value is the attained maximum of the success probabilities of pairs of
deterministic answer functions, and also the attained maximum over distributions on such pairs
drawn independently of the questions (Holenstein, Definition 2.2 and equation (2.5)). -/
theorem isGreatest_successProb_and_shared_randomness [Nonempty A] [Nonempty B] :
    IsGreatest (Set.range G.successProb) G.value ∧
      IsGreatest (Set.range fun ρ : PMF ((X → A) × (Y → B)) =>
        winProb (ρ.bind fun σ =>
          G.questionLaw.map fun q => G.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2))) G.value :=
  ⟨G.isGreatest_successProb, G.isGreatest_shared_randomness⟩

end TwoProverGame
end Cslib.Complexity.PCP
