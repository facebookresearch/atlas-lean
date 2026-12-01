/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma

/-!
# The difference lemma for events, from the game form

`advantage_le_winProb_of_eq_of_not_bad` is the difference lemma for games: outcome maps
`A B F : Ω → Bool` on one probability space `μ`. Its event form is generic probability and
lives in `MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma`:
`PMF.abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq` (Shoup's Lemma 1 and Boneh and Shoup's
Theorem 4.7: if `W₀ \ Z = W₁ \ Z`, then `|Pr[W₀] - Pr[W₁]| ≤ Pr[Z]`) and
`PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl`. This file is the bridge between the
two forms: the success probability of the game `μ.map A` is the `μ.toOuterMeasure` probability
of the event on which `A` outputs `1` (`winProb_map_eq_toReal_toOuterMeasure`, and
`winProb_map_decide_mem` for membership tests).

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

/-- A game that tests membership in an event `S` succeeds with the probability of `S`. -/
theorem winProb_map_decide_mem {Ω : Type*} (μ : PMF Ω) (S : Set Ω) [DecidablePred (· ∈ S)] :
    winProb (μ.map fun ω => decide (ω ∈ S)) = (μ.toOuterMeasure S).toReal := by
  rw [winProb_map_eq_toReal_toOuterMeasure]
  have hS : {ω : Ω | decide (ω ∈ S) = true} = S := by
    ext ω
    simp
  simp only [hS]

end Cslib.Crypto.Framework
