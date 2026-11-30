/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage

/-!
# The difference lemma for events

`advantage_le_winProb_of_eq_of_not_bad` is the difference lemma for games: outcome maps
`A B F : Ω → Bool` on one probability space `μ`. This file states it for events, sets of outcomes
measured by `μ.toOuterMeasure`, in the form of Shoup's Lemma 1 and Boneh and Shoup's Theorem 4.7,
and derives it from the game form:

* `winProb_map_eq_toReal_toOuterMeasure`: the game `μ.map A` succeeds with the probability of the
  event `{ω | A ω = true}`;
* `abs_toOuterMeasure_sub_le_of_sdiff_eq` (**the difference lemma for events**): if
  `W₀ \ Z = W₁ \ Z`, that is `W₀ ∧ ¬Z` occurs exactly when `W₁ ∧ ¬Z` does, then
  `|Pr[W₀] - Pr[W₁]| ≤ Pr[Z]`;
* `abs_toOuterMeasure_map_sub_le_of_eqOn_compl`: two experiments that compute their outcomes from
  the same random value and agree outside a bad event `Bad` give every event of outcomes
  probabilities at most `Pr[Bad]` apart.

The fundamental lemma for stateful oracle handlers that are identical until bad, where the two
games are separate programs rather than two outcome maps of one random value, is a different
statement and is not proved here.

## References

* V. Shoup, *Sequences of games: a tool for taming complexity in security proofs*, IACR ePrint
  2004/332, Lemma 1.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Theorem 4.7.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- The success probability of the game `μ.map A` is the probability, under `μ`, of the event
`{ω | A ω = true}` on which the outcome map `A` outputs `1`. -/
theorem winProb_map_eq_toReal_toOuterMeasure {Ω : Type*} (μ : PMF Ω) (A : Ω → Bool) :
    winProb (μ.map A) = (μ.toOuterMeasure {ω | A ω = true}).toReal := by
  rw [winProb, PMF.map_apply, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun ω => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]
  by_cases h : A ω = true
  · simp [h]
  · simp [h]

/-- **The difference lemma for events** (Shoup, Lemma 1; Boneh and Shoup, Theorem 4.7). Let
`W₀`, `W₁` and `Z` be events of a probability space `μ` such that `W₀ ∧ ¬Z` occurs exactly when
`W₁ ∧ ¬Z` does, that is `W₀ \ Z = W₁ \ Z`. Then `|Pr[W₀] - Pr[W₁]| ≤ Pr[Z]`. -/
theorem abs_toOuterMeasure_sub_le_of_sdiff_eq {Ω : Type*} (μ : PMF Ω) {W₀ W₁ Z : Set Ω}
    (h : W₀ \ Z = W₁ \ Z) :
    |(μ.toOuterMeasure W₀).toReal - (μ.toOuterMeasure W₁).toReal| ≤
      (μ.toOuterMeasure Z).toReal := by
  classical
  have hagree : ∀ ω, decide (ω ∈ Z) = false →
      decide (ω ∈ W₀) = decide (ω ∈ W₁) := by
    intro ω hF
    have hZ : ω ∉ Z := by
      intro hz
      simp [hz] at hF
    have hmem : (ω ∈ W₀ ∧ ω ∉ Z) ↔ (ω ∈ W₁ ∧ ω ∉ Z) := by
      have e : (ω ∈ W₀ \ Z) ↔ (ω ∈ W₁ \ Z) := by rw [h]
      simpa only [Set.mem_sdiff] using e
    have hiff : ω ∈ W₀ ↔ ω ∈ W₁ :=
      ⟨fun hw₀ => (hmem.mp ⟨hw₀, hZ⟩).1, fun hw₁ => (hmem.mpr ⟨hw₁, hZ⟩).1⟩
    by_cases hw₀ : ω ∈ W₀
    · have hw₁ : ω ∈ W₁ := hiff.mp hw₀
      simp [hw₀, hw₁]
    · have hw₁ : ω ∉ W₁ := fun hh => hw₀ (hiff.mpr hh)
      simp [hw₀, hw₁]
  have key := advantage_le_winProb_of_eq_of_not_bad μ (fun ω => decide (ω ∈ W₀))
    (fun ω => decide (ω ∈ W₁)) (fun ω => decide (ω ∈ Z)) hagree
  simp only [advantage, winProb_map_eq_toReal_toOuterMeasure] at key
  have e₀ : {ω : Ω | decide (ω ∈ W₀) = true} = W₀ := by ext ω; simp
  have e₁ : {ω : Ω | decide (ω ∈ W₁) = true} = W₁ := by ext ω; simp
  have eZ : {ω : Ω | decide (ω ∈ Z) = true} = Z := by ext ω; simp
  rw [e₀, e₁, eZ] at key
  exact key

/-- **The difference lemma for two experiments on the same random value.** The experiments `X₀`
and `X₁` compute their outcomes from one value drawn from `μ` and agree on every value outside
the bad event `Bad`. Then every event `E` of outcomes has
`|Pr[X₀ ∈ E] - Pr[X₁ ∈ E]| ≤ Pr[Bad]`. -/
theorem abs_toOuterMeasure_map_sub_le_of_eqOn_compl {Ω α : Type*} (μ : PMF Ω) {X₀ X₁ : Ω → α}
    {Bad : Set Ω} (h : Set.EqOn X₀ X₁ Badᶜ) (E : Set α) :
    |((μ.map X₀).toOuterMeasure E).toReal - ((μ.map X₁).toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure Bad).toReal := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine abs_toOuterMeasure_sub_le_of_sdiff_eq μ ?_
  ext ω
  simp only [Set.mem_sdiff, Set.mem_preimage]
  constructor
  · rintro ⟨hE, hBad⟩
    have hEq : X₀ ω = X₁ ω := h hBad
    refine ⟨?_, hBad⟩
    rw [← hEq]
    exact hE
  · rintro ⟨hE, hBad⟩
    have hEq : X₀ ω = X₁ ω := h hBad
    refine ⟨?_, hBad⟩
    rw [hEq]
    exact hE

end Cslib.Crypto.Framework
