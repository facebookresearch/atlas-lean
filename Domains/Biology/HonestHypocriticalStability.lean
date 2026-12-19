/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
import Mathlib.Tactic.Linarith

/-!
# Evolutionary stability of honest and hypocritical action rules

For `0 < c < b`, `0 < p < 1` and `0 < q < 1`, over the model of
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`, at negligibly small but positive
error rates: unconditional defection `DDDD` is a strict evolutionarily stable strategy (ESS)
under every norm, and the only one when `b / c` is below both `q̄ / q` and `q̄ / p`; the
hypocritical rule `CDDD` is a strict ESS under some norm when `b / c > q̄ / p`; the honest
rule `CDCD` is a strict ESS exactly when `b / c > q̄ / q` and each situation is assessed by
Simple Standing, Stern Judging or Shunning (9 such norms); `CCCD` and `CDCC` are strict ESS
under some norm when `b / c > q̄ / ((1 - p) * q)` and `b / c > q̄ / (p * q)` respectively;
and `q̄ / q = 1 + p * (1 - q) / q < 1 / q`.

## Main definitions

* `IsStrictESSUnderRareErrors`: a rule is the unique best response to itself at all small
  enough positive error rates.

## Main results

* `honest_hypocritical_stability`: the thresholds above, with the counts of rules and norms.

## References

* H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and private interactions",
  PLoS Comput. Biol. 11(11) (2015), e1004527, Models and Results, Figs. 1–3, and S1 Text,
  Sections 1–5; <https://doi.org/10.1371/journal.pcbi.1004527>.
-/

@[expose] public section

namespace WantedExt.Biology.HonestHypocriticalStabilityWanted

open Domains.Biology.Ecology.IndirectReciprocityPublicPrivate

/-- **Strict evolutionary stability at rare errors.** For the benefit `b` and cost `c` of
cooperation, the frequency `p` of public interactions, the observation probability `q` of private
ones, the social norm `n` and the action rule `a`, `IsStrictESSUnderRareErrors b c p q n a` holds
when there is `ε > 0` such that, for all error rates `e` with `0 < e s < ε` in both situations,
`a` is the unique best response to itself: every other action rule `t` has
`mutantPayoff b c p q e n t a < mutantPayoff b c p q e n a a`. -/
def IsStrictESSUnderRareErrors (b c p q : ℝ) (n : SocialNorm) (a : ActionRule) : Prop :=
  ∃ ε > 0, ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < ε) →
    ∀ t : ActionRule, t ≠ a → mutantPayoff b c p q e n t a < mutantPayoff b c p q e n a a

/-- A unique best response at rare errors is evolutionarily stable there. -/
private theorem ess_of_strict (b c p q : ℝ) (n : SocialNorm) (a : ActionRule)
    (h : IsStrictESSUnderRareErrors b c p q n a) : IsESSUnderRareErrors b c p q n a := by
  obtain ⟨ε, hε, hall⟩ := h
  exact ⟨ε, hε, fun e he t ht => Or.inl (hall e he t ht)⟩

/-- Strict stability follows when each move is strictly best below some positive rate.
Adapts `isESSUnderRareErrors_of_forall_lt` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate` to the strict notion
`IsStrictESSUnderRareErrors`. -/
private theorem isStrictESS_of_forall_lt (b c p q : ℝ) (n : SocialNorm) (a : ActionRule)
    {δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) (hδ : 0 < δ)
    (h : ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < δ ∧ e s < 1 / 4) →
      ∀ s r x, x ≠ a s r →
        actionValue c q e n (marginalValue b p q a) s r x <
          actionValue c q e n (marginalValue b p q a) s r (a s r)) :
    IsStrictESSUnderRareErrors b c p q n a := by
  refine ⟨min δ (1 / 4), lt_min hδ (by linarith), fun e he t ht => ?_⟩
  have he' : ∀ s, 0 < e s ∧ e s < δ ∧ e s < 1 / 4 := fun s =>
    ⟨(he s).1, (he s).2.trans_le (min_le_left _ _), (he s).2.trans_le (min_le_right _ _)⟩
  exact mutantPayoff_lt_of_forall_lt hp hp1 hq
    (fun s => ⟨(he' s).1, by linarith [(he' s).2.2]⟩) (h e he') ht

/-- Per-move strict best response from the signs of `C` minus `D` there. -/
private theorem forall_lt_of_signs (c q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (v : ℝ)
    (a : ActionRule)
    (h : ∀ s r, (a s r = .C → 0 < actionValue c q e n v s r .C - actionValue c q e n v s r .D) ∧
      (a s r = .D → actionValue c q e n v s r .C - actionValue c q e n v s r .D < 0)) :
    ∀ s r x, x ≠ a s r → actionValue c q e n v s r x < actionValue c q e n v s r (a s r) := by
  intro s r x hx
  obtain ⟨hC, hD⟩ := h s r
  cases hxa : a s r
  · rw [hxa] at hx
    cases x
    · exact absurd rfl hx
    · linarith [hC hxa]
  · rw [hxa] at hx
    cases x
    · linarith [hD hxa]
    · exact absurd rfl hx

/-- The mean observation probability is positive. -/
private theorem meanObs_pos (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) :
    0 < meanObs p q := by
  unfold meanObs
  nlinarith

/-- Rearranged error-rate bound for the thresholds. -/
private theorem lt_mul_one_sub_two_mul {c m K x : ℝ} (hcm : 0 < c * m) (hK : c * m < K)
    (hx : x < (K - c * m) / (2 * K)) : c * m < K * (1 - 2 * x) := by
  have hK0 : 0 < K := by linarith
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith

/-- Simple Standing in public, every observed private action good. Follows the proof of
`honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private def normCDDD : SocialNorm
  | .inPublic => simpleStanding
  | .inPrivate => fun _ _ => .G

/-- Scoring in public and Simple Standing in private. Follows the proof of
`honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private def normCCCD : SocialNorm
  | .inPublic => scoring
  | .inPrivate => simpleStanding

/-- Simple Standing in public and Scoring in private. Follows the proof of
`honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private def normCDCC : SocialNorm
  | .inPublic => simpleStanding
  | .inPrivate => scoring

/-- Unconditional defection is strictly stable under every norm. Follows the proof of
`honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private theorem strict_DDDD (b c p q : ℝ) (hc : 0 < c) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 ≤ q) (n : SocialNorm) :
    IsStrictESSUnderRareErrors b c p q n (rule .D .D .D .D) := by
  refine ⟨1, one_pos, fun e he t ht => ?_⟩
  refine mutantPayoff_lt_of_forall_lt hp hp1 hq (fun s => ⟨(he s).1, (he s).2⟩) ?_ ht
  apply forall_lt_of_signs
  intro s r
  have hv : marginalValue b p q (rule .D .D .D .D) = 0 := by simp [marginalValue_rule]
  rw [actionValue_C_sub_D, hv]
  cases s <;> cases r <;> simp <;> linarith

/-- The hypocritical rule is strictly stable under a norm above `q̄ / p`. Follows the
proof of `honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private theorem strict_CDDD (b c p q : ℝ) (hc : 0 < c) (hbc : c < b) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 ≤ q) (hr : meanObs p q / p < b / c) :
    ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .D .D) := by
  have hm : 0 < meanObs p q := meanObs_pos p q hp hp1 hq
  have hb : 0 < b := hc.trans hbc
  have hcm : 0 < c * meanObs p q := mul_pos hc hm
  have hK : c * meanObs p q < b * p := by
    have := (div_lt_div_iff₀ hp hc).1 hr
    linarith
  refine ⟨normCDDD, isStrictESS_of_forall_lt b c p q normCDDD (rule .C .D .D .D) hp hp1 hq
    (δ := (b * p - c * meanObs p q) / (2 * (b * p)))
    (div_pos (by linarith) (by positivity)) fun e he => ?_⟩
  have hv : marginalValue b p q (rule .C .D .D .D) = b * p / meanObs p q := by
    simp [marginalValue_rule]
  have h1 := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
  have h2 : c < marginalValue b p q (rule .C .D .D .D) * (1 - 2 * e .inPublic) := by
    rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
    linarith
  apply forall_lt_of_signs
  intro s r
  rw [actionValue_C_sub_D]
  cases s <;> cases r <;> simp [normCDDD, simpleStanding] <;> linarith

/-- The honest rule is strictly stable under the honest norms above `q̄ / q`. Follows the
proof of `honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private theorem strict_CDCD_of (b c p q : ℝ) (hc : 0 < c) (hbc : c < b) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1) (n : SocialNorm)
    (hr : meanObs p q / q < b / c)
    (hn : ∀ s, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning) :
    IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .D) := by
  have hm : 0 < meanObs p q := meanObs_pos p q hp hp1 hq.le
  have hb : 0 < b := hc.trans hbc
  have hcm : 0 < c * meanObs p q := mul_pos hc hm
  have hv : marginalValue b p q (rule .C .D .C .D) = b / meanObs p q := by
    simp [marginalValue_rule]
  have hK : c * meanObs p q < q * b := by
    have := (div_lt_div_iff₀ hq hc).1 hr
    linarith
  have hcol : ∀ s, n s .G .C = .G ∧ n s .G .D = .B ∧ ¬(n s .B .C = .G ∧ n s .B .D = .B) :=
    fun s => (honest_assessment_iff (n s)).1 (hn s)
  refine isStrictESS_of_forall_lt b c p q n (rule .C .D .C .D) hp hp1 hq.le
    (δ := (q * b - c * meanObs p q) / (2 * (q * b))) (div_pos (by linarith) (by positivity))
    fun e he => ?_
  have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
  have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
  have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
  have he₂ : 0 < 1 - 2 * e .inPrivate := by linarith [(he .inPrivate).2.2]
  have k₁ : c < marginalValue b p q (rule .C .D .C .D) * (1 - 2 * e .inPublic) := by
    rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
    nlinarith
  have k₂ : c < q * marginalValue b p q (rule .C .D .C .D) * (1 - 2 * e .inPrivate) := by
    rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
    linarith
  have bad : ∀ s, goodRecord (e s) (n s .B .C) - goodRecord (e s) (n s .B .D) ≤ 0 := by
    intro s
    have hes := (he s).2.2
    have hcs := (hcol s).2.2
    cases hC : n s .B .C <;> cases hD : n s .B .D <;> simp [hC, hD] at hcs ⊢
    linarith
  apply forall_lt_of_signs
  intro s r
  rw [actionValue_C_sub_D]
  cases s <;> cases r
  · simp only [rule_inPublic_G, (hcol .inPublic).1, (hcol .inPublic).2.1]
    simp only [obs_inPublic, goodRecord_G, goodRecord_B]
    refine ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
  · have := bad .inPublic
    simp only [rule_inPublic_B, obs_inPublic, one_mul]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    nlinarith
  · simp only [rule_inPrivate_G, (hcol .inPrivate).1, (hcol .inPrivate).2.1]
    simp only [obs_inPrivate, goodRecord_G, goodRecord_B]
    refine ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
  · have := bad .inPrivate
    simp only [rule_inPrivate_B, obs_inPrivate]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    nlinarith

/-- The rule `CCCD` is strictly stable under a norm above `q̄ / ((1 - p) * q)`. Follows
the proof of `honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private theorem strict_CCCD (b c p q : ℝ) (hc : 0 < c) (hbc : c < b) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hr : meanObs p q / ((1 - p) * q) < b / c) :
    ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .C .C .D) := by
  have hm : 0 < meanObs p q := meanObs_pos p q hp hp1 hq.le
  have hb : 0 < b := hc.trans hbc
  have hp1' : 0 < 1 - p := by linarith
  have hcm : 0 < c * meanObs p q := mul_pos hc hm
  have hK : c * meanObs p q < (1 - p) * q * b := by
    have := (div_lt_div_iff₀ (mul_pos hp1' hq) hc).1 hr
    linarith
  refine ⟨normCCCD, isStrictESS_of_forall_lt b c p q normCCCD (rule .C .C .C .D) hp hp1 hq.le
    (δ := ((1 - p) * q * b - c * meanObs p q) / (2 * ((1 - p) * q * b)))
    (div_pos (by linarith) (by positivity)) fun e he => ?_⟩
  have hv : marginalValue b p q (rule .C .C .C .D) = b * (1 - p) / meanObs p q := by
    simp [marginalValue_rule]
  have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
  have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
  have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
  have k₁ : c < marginalValue b p q (rule .C .C .C .D) * (1 - 2 * e .inPublic) := by
    rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
    nlinarith
  have k₂ : c < q * marginalValue b p q (rule .C .C .C .D) * (1 - 2 * e .inPrivate) := by
    rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
    linarith
  apply forall_lt_of_signs
  intro s r
  rw [actionValue_C_sub_D]
  cases s <;> cases r <;> simp [normCCCD, scoring, simpleStanding] <;> linarith

/-- The rule `CDCC` is strictly stable under a norm above `q̄ / (p * q)`. Follows the
proof of `honest_and_hypocritical_rules_ess` in
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. -/
private theorem strict_CDCC (b c p q : ℝ) (hc : 0 < c) (hbc : c < b) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1) (hr : meanObs p q / (p * q) < b / c) :
    ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .C) := by
  have hm : 0 < meanObs p q := meanObs_pos p q hp hp1 hq.le
  have hb : 0 < b := hc.trans hbc
  have hcm : 0 < c * meanObs p q := mul_pos hc hm
  have hK : c * meanObs p q < p * q * b := by
    have := (div_lt_div_iff₀ (mul_pos hp hq) hc).1 hr
    linarith
  refine ⟨normCDCC, isStrictESS_of_forall_lt b c p q normCDCC (rule .C .D .C .C) hp hp1 hq.le
    (δ := (p * q * b - c * meanObs p q) / (2 * (p * q * b)))
    (div_pos (by linarith) (by positivity)) fun e he => ?_⟩
  have hv : marginalValue b p q (rule .C .D .C .C) = b * p / meanObs p q := by
    simp [marginalValue_rule]
  have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
  have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
  have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
  have k₁ : c < marginalValue b p q (rule .C .D .C .C) * (1 - 2 * e .inPublic) := by
    rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
    nlinarith
  have k₂ : c < q * marginalValue b p q (rule .C .D .C .C) * (1 - 2 * e .inPrivate) := by
    rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
    linarith
  apply forall_lt_of_signs
  intro s r
  rw [actionValue_C_sub_D]
  cases s <;> cases r <;> simp [normCDCC, scoring, simpleStanding] <;> linarith

/-- Nine norms assess both situations honestly. -/
private theorem card_honest_norms :
    Fintype.card {n : SocialNorm //
        ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning} = 9 := by
  decide

/-- **Evolutionary stability of honest and hypocritical action rules.** Across all 256 norms:
unconditional defection `DDDD` is an ESS under every norm; it is the only ESS when `b / c` is
below both `q̄ / q` and `q̄ / p`; above `q̄ / p` the hypocritical rule `CDDD` is an ESS under
suitable norms; the honest rule `CDCD` is an ESS exactly when `b / c > q̄ / q` and each situation
is assessed by Simple Standing, Stern Judging or Shunning (9 such norms); above
`q̄ / ((1 - p) * q)` the rule `CCCD`, and above `q̄ / (p * q)` the rule `CDCC`, are ESS under
suitable norms. Moreover `q̄ / q = 1 + p * (1 - q) / q < 1 / q`.

The model is `Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`: donor cooperation costs
`c` and confers benefit `b`; interactions are public with probability `p` (always observed) and
private otherwise (observed with probability `q`); `q̄ = meanObs p q`; the rules `XYZW` are
`rule X Y Z W`, giving the action toward good and bad recipients in public, then in private.
An ESS is the strict notion `IsStrictESSUnderRareErrors`, the unique best response at all small
positive error rates, with payoffs `mutantPayoff`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and
private interactions", PLoS Computational Biology 11 (2015), e1004527,
Introduction, Models and Results, and S1 Text, Sections 1.1, 2.3, 3.4 and 4.1,
https://doi.org/10.1371/journal.pcbi.1004527. -/
public theorem honest_hypocritical_stability (b c p q : ℝ) (hc : 0 < c)
    (hbc : c < b) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    let qb := meanObs p q
    (∀ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .D .D .D .D)) ∧
      ((b / c < qb / q ∧ b / c < qb / p) →
        ∀ n : SocialNorm, ∀ a : ActionRule,
          IsStrictESSUnderRareErrors b c p q n a → a = rule .D .D .D .D) ∧
      ((qb / p < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .D .D)) ∧
      (∀ n : SocialNorm,
        IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .D) ↔
          (qb / q < b / c ∧
            ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning)) ∧
      (Fintype.card
            {n : SocialNorm //
              ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning} =
          9) ∧
      ((qb / ((1 - p) * q) < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .C .C .D)) ∧
      ((qb / (p * q) < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .C)) ∧
      (qb / q = 1 + p * (1 - q) / q ∧ qb / q < 1 / q) ∧
      (Fintype.card ActionRule = 16 ∧ Fintype.card SocialNorm = 256)
    := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1'⟩ := hq
  have hq1 : q ≤ 1 := hq1'.le
  obtain ⟨c16, c256, _, hOnly, _, hCDCD, _, _, harith⟩ :=
    honest_and_hypocritical_rules_ess hc hbc hp0 hp1 hq0 hq1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => strict_DDDD b c p q hc hp0 hp1 hq0.le n
  · intro hr n a ha
    exact hOnly hr.1 hr.2 n a (ess_of_strict b c p q n a ha)
  · intro hr
    exact strict_CDDD b c p q hc hbc hp0 hp1 hq0.le hr
  · intro n
    constructor
    · intro ha
      exact (hCDCD n).1 (ess_of_strict b c p q n (rule .C .D .C .D) ha)
    · rintro ⟨hr, hn⟩
      exact strict_CDCD_of b c p q hc hbc hp0 hp1 hq0 hq1 n hr hn
  · exact card_honest_norms
  · intro hr
    exact strict_CCCD b c p q hc hbc hp0 hp1 hq0 hq1 hr
  · intro hr
    exact strict_CDCC b c p q hc hbc hp0 hp1 hq0 hq1 hr
  · exact harith hq1'
  · exact ⟨c16, c256⟩

end WantedExt.Biology.HonestHypocriticalStabilityWanted
