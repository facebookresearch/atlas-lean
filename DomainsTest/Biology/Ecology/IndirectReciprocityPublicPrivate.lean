/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for `Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`:

* **counts**: there are `16` action rules and `256` second-order social norms;
* **assessment rules**: Simple Standing, Stern Judging and Shunning call cooperation with a good
  recipient good and defection against one bad, Scoring calls cooperation with a bad recipient
  good and defection against one bad, and Scoring is none of the other three;
* **equilibrium**: with `p = q = 1/2` and both error rates `1/10`, honest residents (`CDCD`) are
  good with probability `9/10` under Stern Judging in both situations and `1/2` under Shunning in
  both (the source's ESS `5γ` and `8γ`), computed from the definitions, and their reputation
  dynamics rest there;
* **payoff**: honest residents under Stern Judging earn `(b - c) · 9/10 / 2 = 9/20` per interaction
  for `b = 2` and `c = 1`;
* **thresholds**: for `b = 5`, `c = 1` and `p = q = 1/2`, so that `q̄ = 3/4` and `q̄/q = 3/2`, the
  honest rule is stable under Stern Judging and not under Scoring, and the hypocritical rule is
  stable under some norm (`q̄/p = 3/2`);
* **only `DDDD`**: for `b/c = 3/2` and `p = q = 1/4`, so that `q̄/q = q̄/p = 7/4`, only `DDDD` is
  stable, as in the region the source finds for `1 < b/c < 2`;
* **no errors**: with both error rates `0`, under Stern Judging, honest residents are all good,
  and `CDCC`, which differs from `CDCD` only against bad recipients, earns as much as `CDCD`
  both among `CDCD` residents and among `CDCC` residents, so `CDCD` is not evolutionarily stable
  there for `b = 5`, `c = 1` and `p = q = 1/2`; under Shunning, every fraction of good players
  is a rest point of the honest residents' reputation dynamics. -/

namespace DomainsTest.Biology.Ecology.IndirectReciprocityPublicPrivate

open Domains.Biology.Ecology.IndirectReciprocityPublicPrivate

example : Fintype.card ActionRule = 16 := card_actionRule

example : Fintype.card SocialNorm = 256 := card_socialNorm

example : simpleStanding .G .C = .G ∧ simpleStanding .G .D = .B ∧ simpleStanding .B .D = .G := by
  decide

example : scoring .B .C = .G ∧ scoring .B .D = .B := by
  decide

example : scoring ≠ simpleStanding ∧ scoring ≠ sternJudging ∧ scoring ≠ shunning := by
  decide

example :
    goodFraction (1 / 2) (1 / 2) (fun _ => 1 / 10) (fun _ => sternJudging) (rule .C .D .C .D) =
      9 / 10 := by
  norm_num [goodFraction, goodInflow, recordedGood, meanObs, sternJudging]

example :
    goodFraction (1 / 2) (1 / 2) (fun _ => 1 / 10) (fun _ => shunning) (rule .C .D .C .D) =
      1 / 2 := by
  norm_num [goodFraction, goodInflow, recordedGood, meanObs, shunning]

example :
    reputationDrift (1 / 2) (1 / 2) (fun _ => 1 / 10) (fun _ => sternJudging) (rule .C .D .C .D)
      (9 / 10) (9 / 10) = 0 := by
  norm_num [reputationDrift, goodInflow, recordedGood, meanObs, sternJudging]

example :
    mutantPayoff 2 1 (1 / 2) (1 / 2) (fun _ => 1 / 10) (fun _ => sternJudging) (rule .C .D .C .D)
      (rule .C .D .C .D) = 9 / 20 := by
  norm_num [mutantPayoff, coopWeight, goodFraction, goodInflow, recordedGood, meanObs,
    sternJudging]

example : IsESSUnderRareErrors 5 1 (1 / 2) (1 / 2) (fun _ => sternJudging) (rule .C .D .C .D) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := honest_and_hypocritical_rules_ess (b := 5) (c := 1)
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h _).2 ⟨by norm_num [meanObs], fun _ => Or.inr (Or.inl rfl)⟩

example : ¬ IsESSUnderRareErrors 5 1 (1 / 2) (1 / 2) (fun _ => scoring) (rule .C .D .C .D) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := honest_and_hypocritical_rules_ess (b := 5) (c := 1)
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [h]
  rintro ⟨-, hs⟩
  rcases hs .inPublic with h' | h' | h' <;> revert h' <;> decide

example : ∃ n, IsESSUnderRareErrors 5 1 (1 / 2) (1 / 2) n (rule .C .D .D .D) := by
  obtain ⟨-, -, -, -, h, -⟩ := honest_and_hypocritical_rules_ess (b := 5) (c := 1)
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact h (by norm_num [meanObs])

example (n : SocialNorm) (a : ActionRule)
    (ha : IsESSUnderRareErrors (3 / 2) 1 (1 / 4) (1 / 4) n a) : a = rule .D .D .D .D := by
  obtain ⟨-, -, -, h, -⟩ := honest_and_hypocritical_rules_ess (b := 3 / 2) (c := 1)
    (p := 1 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact h (by norm_num [meanObs]) (by norm_num [meanObs]) n a ha

example :
    goodFraction (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging) (rule .C .D .C .D) = 1 := by
  norm_num [goodFraction, goodInflow, recordedGood, meanObs, sternJudging]

example :
    ¬ MathlibExt.GameTheory.EvolutionaryGame.IsEvolutionarilyStable
      (mutantPayoff 5 1 (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging))
      (rule .C .D .C .D) := by
  intro h
  have h₁ : mutantPayoff 5 1 (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging)
      (rule .C .D .C .C) (rule .C .D .C .D) =
        mutantPayoff 5 1 (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging)
          (rule .C .D .C .D) (rule .C .D .C .D) := by
    norm_num [mutantPayoff, coopWeight, goodFraction, goodInflow, recordedGood, meanObs,
      sternJudging]
  have h₂ : mutantPayoff 5 1 (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging)
      (rule .C .D .C .C) (rule .C .D .C .C) =
        mutantPayoff 5 1 (1 / 2) (1 / 2) (fun _ => 0) (fun _ => sternJudging)
          (rule .C .D .C .D) (rule .C .D .C .C) := by
    norm_num [mutantPayoff, coopWeight, goodFraction, goodInflow, recordedGood, meanObs,
      sternJudging]
  rcases h (rule .C .D .C .C) (by decide) with h' | ⟨-, h'⟩
  · exact h'.ne h₁
  · exact h'.ne h₂

example (g : ℝ) :
    reputationDrift (1 / 2) (1 / 2) (fun _ => 0) (fun _ => shunning) (rule .C .D .C .D) g g =
      0 := by
  simp [reputationDrift, goodInflow, recordedGood, meanObs, shunning]
  ring

end DomainsTest.Biology.Ecology.IndirectReciprocityPublicPrivate
