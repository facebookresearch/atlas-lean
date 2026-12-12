/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TransparentGame
public import MathlibExt.GameTheory.EvolutionaryGame
import Mathlib.Tactic.LinearCombination

/-!
# Nash equilibria of the one-shot transparent anti-coordination game

In the transparent anti-coordination game (Unakafov et al. 2020) the action `A₁` is insisting,
`A₂` is accommodating, and the payoffs satisfy `S > T > R > P`. Player 1 sees the partner's
choice with probability `p₁₂` and player 2 with probability `p₂₁`. A player who sees the partner
act should do the opposite: every strategy `(s₁; s₂; s₃)` is dominated by `(s₁; 0; s₃)` and by
`(s₁; s₂; 1)` (the source's Lemma 5). For `p₁₂ ≤ p₂₁`, among the pairs of strategies
`(x; 0; 1)` with `x ∈ {0, 1}`, player 1 accommodating blindly and player 2 insisting blindly is a
Nash equilibrium exactly when condition (5) holds, the reverse exactly when condition (6)
holds, and both insisting blindly when (6) fails (Proposition 4 and Lemma 6). Condition (5)
implies (6) (Remark 1), and when (5) holds the strategies `(s¹₁; 0; 1)` and `(s²₁; 0; 1)` of
equation (7) form a Nash equilibrium. All of this holds as soon as `S > T > R` and `S > P`
(Proposition 8), which includes the Hawk–Dove and Leader games. Beyond the source, both
insisting blindly is also a Nash equilibrium when (6) holds with equality, both accommodating
blindly never is, and the equilibrium of (7) is mixed (with both blind entries strictly between
`0` and `1`) when (5) holds strictly.

## Main results

* `nash_equilibria_and_dominance`: what the source states, among the strategies `(x; 0; 1)`:
  the dominance, the three listed equilibria (the third only when condition (6) fails), (5)
  implying (6), the equilibrium of equation (7), and the equilibria for the payoffs
  `(S, T, R, P) = (4, 3, 2, 1)` at equal visibilities.

Our own derivations, which the source does not state as results:

* `expectedPayoff_le_opposite`: the dominating strategies earn at least as much against every
  partner strategy (used, not stated, in the source's proof of Lemma 6);
* `isNash_insist_insist_iff`: both insisting blindly is a Nash equilibrium exactly when (6) fails
  or holds with equality;
* `expectedPayoff_blind_insist_of_eq`: at equality in (6), player 2's blind actions against
  `(1; 0; 1)` pay the same;
* `not_isNash_accommodate_accommodate`: both accommodating blindly is never a Nash equilibrium;
* `le_half_of_le_of_add_le_one`: `p₁₂ ≤ 1/2`, so the denominator `1 - p₁₂` of (5) is positive;
* `mixed_entries_mem_Ioo`: the entries of equation (7) lie strictly between `0` and `1` when (5)
  holds strictly;
* `expectedPayoff_endpoint_eq` and `isNash_endpoint_iff`: the endpoint `p₁₂ = 0`, `p₂₁ = 1`;
* `example_mixed_mem`: the example's symmetric equilibrium is mixed.

## Implementation notes

The game has Nash equilibria in other strategies too: for the payoffs
`(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = 1/4`, the pair `((1; 0; 0), (1; 0; 0))` is one,
while `((1; 0; 1), (1; 0; 1))` is not. The classification is therefore stated, as in the source's
proof, among the strategies `(x; 0; 1)`, each of which earns at least as much as every strategy
with first entry `x`.

## References

* A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf, "Emergence
  and suppression of cooperation by action visibility in transparent games", PLoS Comput. Biol.
  16(1) (2020) e1007588, Methods: Lemmas 5–6, Proposition 4 with conditions (5)–(8), Remark 1,
  Corollary 7 and Proposition 8, <https://doi.org/10.1371/journal.pcbi.1007588>.
-/

@[expose] public section

open MathlibExt.GameTheory Domains.Biology.Dynamics.TransparentGame

namespace Domains.Biology.Dynamics.TransparentAntiCoordination

variable {R S T P : ℝ}

/-! ### Dominance -/

/- For a player who sees the partner's choice with probability `a ≥ 0` (the partner's
probability `b` being arbitrary), and payoffs with `R ≤ T`, accommodating after seeing the
partner insist earns at least as much against every partner strategy. -/
private lemma expectedPayoff_le_s₂_zero (hRT : R ≤ T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (s s' : Strategy) :
    expectedPayoff R S T P a b s s' ≤ expectedPayoff R S T P a b ⟨s.s₁, 0, s.s₃⟩ s' := by
  rw [expectedPayoff_update_s₂ s s' 0, Set.Icc.coe_zero]
  have := mul_nonneg (mul_nonneg (mul_nonneg ha (unitInterval.nonneg s'.s₁))
    (unitInterval.nonneg s.s₂)) (sub_nonneg.mpr hRT)
  linarith

/- For a player who sees the partner's choice with probability `a ≥ 0` (the partner's
probability `b` being arbitrary), and payoffs with `P ≤ S`, insisting after seeing the partner
accommodate earns at least as much against every partner strategy. -/
private lemma expectedPayoff_le_s₃_one (hPS : P ≤ S) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (s s' : Strategy) :
    expectedPayoff R S T P a b s s' ≤ expectedPayoff R S T P a b ⟨s.s₁, s.s₂, 1⟩ s' := by
  rw [expectedPayoff_update_s₃ s s' 1, Set.Icc.coe_one]
  have := mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (unitInterval.le_one s'.s₁)))
    (sub_nonneg.mpr (unitInterval.le_one s.s₃))) (sub_nonneg.mpr hPS)
  linarith

/-- **Seeing the partner act and doing the opposite never earns less.** For payoffs with
`R ≤ T` and `P ≤ S`, write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩` and `E_{a,b}` for
`expectedPayoff R S T P a b`, the payoff of a player who sees the partner's choice with
probability `a ≥ 0` while the partner sees the player's with probability `b`, any real number.
Against every partner strategy, `(s₁; 0; s₃)` (accommodating after seeing the partner insist)
and `(s₁; s₂; 1)` (insisting after seeing the partner accommodate) each earn under `E_{a,b}` at
least as much as `(s₁; s₂; s₃)`.

The source does not state this as a result: Lemma 5 of Unakafov et al. (2020) states the
dominance in the sense of its Definition 2, comparing the two strategies against each other,
and the source's proof of Lemma 6 uses this stronger form when it takes, by Lemma 5, a best
response among the strategies `(s₁; 0; 1)`. It is derived here from the source's equation (1). -/
theorem expectedPayoff_le_opposite (hRT : R ≤ T) (hPS : P ≤ S) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (s s' : Strategy) :
    expectedPayoff R S T P a b s s' ≤ expectedPayoff R S T P a b ⟨s.s₁, 0, s.s₃⟩ s' ∧
      expectedPayoff R S T P a b s s' ≤ expectedPayoff R S T P a b ⟨s.s₁, s.s₂, 1⟩ s' :=
  ⟨expectedPayoff_le_s₂_zero hRT ha b s s', expectedPayoff_le_s₃_one hPS ha b s s'⟩

/-! ### Best responses among the strategies `(x; 0; 1)` -/

/- For all real `a`, `b`, `R`, `S`, `T`, `P`: the payoff of `(x; 0; 1)` against `(y; 0; 1)` is
the payoff of `(0; 0; 1)` plus `x` times the gain from insisting blindly,
`(1 - a - b) (y (R - T) + (1 - y) (S - P)) + b (S - T)` (`expectedPayoff_update_s₁`). -/
private lemma expectedPayoff_blind (a b : ℝ) (x y : unitInterval) :
    expectedPayoff R S T P a b ⟨x, 0, 1⟩ ⟨y, 0, 1⟩ =
      expectedPayoff R S T P a b ⟨0, 0, 1⟩ ⟨y, 0, 1⟩ +
        x * ((1 - a - b) * (y * (R - T) + (1 - y) * (S - P)) + b * (S - T)) := by
  rw [expectedPayoff_update_s₁ (p₁ := a) (p₂ := b) ⟨0, 0, 1⟩ ⟨y, 0, 1⟩ x]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

/- For a player who sees the partner's choice with probability `a ≥ 0` (the partner's
probability `b` being arbitrary), and payoffs with `R ≤ T` and `P ≤ S`: `(x; 0; 1)` is a best
response to `(y; 0; 1)` among all strategies exactly when `c ≤ x c` and `0 ≤ x c`, where `c` is
the gain from insisting blindly. -/
private lemma bestResponse_iff (hRT : R ≤ T) (hPS : P ≤ S) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (x y : unitInterval) :
    (∀ t, expectedPayoff R S T P a b t ⟨y, 0, 1⟩ ≤
        expectedPayoff R S T P a b ⟨x, 0, 1⟩ ⟨y, 0, 1⟩) ↔
      (1 - a - b) * (y * (R - T) + (1 - y) * (S - P)) + b * (S - T) ≤
          x * ((1 - a - b) * (y * (R - T) + (1 - y) * (S - P)) + b * (S - T)) ∧
        0 ≤ x * ((1 - a - b) * (y * (R - T) + (1 - y) * (S - P)) + b * (S - T)) := by
  constructor
  · intro h
    have h1 := h ⟨1, 0, 1⟩
    have h0 := h ⟨0, 0, 1⟩
    rw [expectedPayoff_blind a b 1 y, expectedPayoff_blind a b x y, Set.Icc.coe_one] at h1
    rw [expectedPayoff_blind a b x y] at h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h0⟩ t
    have ht0 := unitInterval.nonneg t.s₁
    have ht1 := unitInterval.le_one t.s₁
    calc expectedPayoff R S T P a b t ⟨y, 0, 1⟩
        ≤ expectedPayoff R S T P a b ⟨t.s₁, 0, t.s₃⟩ ⟨y, 0, 1⟩ :=
          expectedPayoff_le_s₂_zero hRT ha b t _
      _ ≤ expectedPayoff R S T P a b ⟨t.s₁, 0, 1⟩ ⟨y, 0, 1⟩ :=
          expectedPayoff_le_s₃_one hPS ha b ⟨t.s₁, 0, t.s₃⟩ _
      _ ≤ expectedPayoff R S T P a b ⟨x, 0, 1⟩ ⟨y, 0, 1⟩ := by
          rw [expectedPayoff_blind a b t.s₁ y, expectedPayoff_blind a b x y]
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr ht1) h0]

/- For visibilities `p, q ≥ 0` and payoffs with `R ≤ T` and `P ≤ S`: `((x; 0; 1), (y; 0; 1))` is
a Nash equilibrium of `game R S T P p q` exactly when `c₁ ≤ x c₁`, `0 ≤ x c₁`, `c₂ ≤ y c₂` and
`0 ≤ y c₂`, where `c₁ = (1 - p - q) (y (R - T) + (1 - y) (S - P)) + q (S - T)` is player 1's gain
from insisting blindly against `(y; 0; 1)` and
`c₂ = (1 - q - p) (x (R - T) + (1 - x) (S - P)) + p (S - T)` is player 2's against `(x; 0; 1)`. -/
private lemma isNash_iff (hRT : R ≤ T) (hPS : P ≤ S) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x y : unitInterval) :
    (game R S T P p q).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ↔
      ((1 - p - q) * (y * (R - T) + (1 - y) * (S - P)) + q * (S - T) ≤
          x * ((1 - p - q) * (y * (R - T) + (1 - y) * (S - P)) + q * (S - T)) ∧
        0 ≤ x * ((1 - p - q) * (y * (R - T) + (1 - y) * (S - P)) + q * (S - T))) ∧
      ((1 - q - p) * (x * (R - T) + (1 - x) * (S - P)) + p * (S - T) ≤
          y * ((1 - q - p) * (x * (R - T) + (1 - x) * (S - P)) + p * (S - T)) ∧
        0 ≤ y * ((1 - q - p) * (x * (R - T) + (1 - x) * (S - P)) + p * (S - T))) := by
  rw [game_isNash_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [bestResponse_iff hRT hPS hp q x y, bestResponse_iff hRT hPS hq p y x]

/-! ### The pure equilibria -/

section Pure

variable {p q : ℝ}

/- For `p, q ≥ 0`, `p + q ≤ 1`, `p ≤ q` and payoffs with `S > T > R` and `S > P`: player 1
accommodating blindly and player 2 insisting blindly is a Nash equilibrium exactly when
condition (5), `q / (1 - p) ≤ (T - R) / (S - R)`, holds. -/
theorem isNash_accommodate_insist_iff (hTS : T < S) (hRT : R < T) (hPS : P < S) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hle : p ≤ q) :
    (game R S T P p q).IsNash ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩] ↔ q / (1 - p) ≤ (T - R) / (S - R) := by
  rw [isNash_iff hRT.le hPS.le hp hq, div_le_div_iff₀ (by linarith) (by linarith)]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q - p) (sub_nonneg.mpr hPS.le)
  have h3 := mul_nonneg hp (sub_nonneg.mpr hTS.le)
  constructor
  · rintro ⟨⟨h, -⟩, -⟩
    linarith
  · intro h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/- For `p, q ≥ 0`, `p + q ≤ 1` and payoffs with `S > T > R` and `S > P`: player 1 insisting
blindly and player 2 accommodating blindly is a Nash equilibrium exactly when condition (6),
`p (S - R) ≤ (1 - q) (T - R)`, holds. -/
theorem isNash_insist_accommodate_iff (hTS : T < S) (hRT : R < T) (hPS : P < S) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (game R S T P p q).IsNash ![⟨1, 0, 1⟩, ⟨0, 0, 1⟩] ↔ p * (S - R) ≤ (1 - q) * (T - R) := by
  rw [isNash_iff hRT.le hPS.le hp hq]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p - q) (sub_nonneg.mpr hPS.le)
  have h3 := mul_nonneg hq (sub_nonneg.mpr hTS.le)
  constructor
  · rintro ⟨-, ⟨h, -⟩⟩
    linarith
  · intro h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/- For `0 ≤ p ≤ q`, `p + q ≤ 1` and payoffs with `S > T > R`: if condition (6) fails or holds
with equality, `(1 - q) (T - R) ≤ p (S - R)`, then so does condition (5),
`(1 - p) (T - R) ≤ q (S - R)`. -/
private lemma five_ge_of_six_ge (hTS : T < S) (hRT : R < T) (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hle : p ≤ q) (h : (1 - q) * (T - R) ≤ p * (S - R)) :
    (1 - p) * (T - R) ≤ q * (S - R) := by
  rcases hp.lt_or_eq with hp0 | rfl
  · -- `p (q (S - R) - (1 - p) (T - R)) ≥ q (p (S - R) - (1 - q) (T - R)) ≥ 0`.
    have hk : 0 ≤ (q - p) * (1 - p - q) := mul_nonneg (by linarith) (by linarith)
    have h1 : 0 ≤ q * (p * (S - R) - (1 - q) * (T - R)) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (q - p) * (1 - p - q) * (T - R) := mul_nonneg hk (by linarith)
    have h3 : 0 ≤ p * (q * (S - R) - (1 - p) * (T - R)) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left hp0).mp h3
    linarith
  · -- At `p = 0` condition (6) failing forces `q = 1`.
    have hq1 : q = 1 := by nlinarith
    subst hq1
    linarith

/- For `p, q ≥ 0`, `p + q ≤ 1`, `p ≤ q` and payoffs with `S > T > R`: condition (5) in the form
`q (S - R) ≤ (1 - p) (T - R)` implies condition (6), `p (S - R) ≤ (1 - q) (T - R)` (the source's
Remark 1). -/
private lemma six_of_five (hTS : T < S) (hRT : R < T) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hle : p ≤ q) (h5 : q * (S - R) ≤ (1 - p) * (T - R)) :
    p * (S - R) ≤ (1 - q) * (T - R) := by
  by_contra h6
  rw [not_le] at h6
  have h56 := le_antisymm h5 (five_ge_of_six_ge hTS hRT hp hpq hle h6.le)
  have hq0 : 0 < q := by
    rcases hq.lt_or_eq with h | h
    · exact h
    · subst h
      have : p = 0 := le_antisymm hle hp
      subst this
      linarith
  have key : p * (q * (S - R) - (1 - p) * (T - R)) =
      q * (p * (S - R) - (1 - q) * (T - R)) + (q - p) * (1 - p - q) * (T - R) := by ring
  rw [h56, sub_self, mul_zero] at key
  have h1 := mul_pos hq0 (sub_pos.mpr h6)
  have h2 : 0 ≤ (q - p) * (1 - p - q) * (T - R) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- **Both players insisting blindly is a Nash equilibrium exactly when
`(1 - p₂₁) (T - R) ≤ p₁₂ (S - R)`.** Write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩`. In
`game R S T P p q` player 1 sees the partner's choice with probability `p = p₁₂` and player 2
with probability `q = p₂₁`. Let `p, q ≥ 0`, `p + q ≤ 1` and `p ≤ q`, and let the payoffs satisfy
`S > T > R` and `S > P`. Then both players playing `(1; 0; 1)` is a Nash equilibrium
(`StrategicGame.IsNash`) if and only if `(1 - q) (T - R) ≤ p (S - R)`, that is, when the source's
condition (6), `p (S - R) ≤ (1 - q) (T - R)`, fails or holds with equality.

This is our derivation from the source's equation (1), not a statement of the source:
Proposition 4 of Unakafov et al. (2020) gives this equilibrium only when (6) fails, and when (6)
holds it presents the other listed equilibria as the only ones. -/
theorem isNash_insist_insist_iff (hTS : T < S) (hRT : R < T) (hPS : P < S) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hle : p ≤ q) :
    (game R S T P p q).IsNash ![⟨1, 0, 1⟩, ⟨1, 0, 1⟩] ↔ (1 - q) * (T - R) ≤ p * (S - R) := by
  rw [isNash_iff hRT.le hPS.le hp hq]
  simp only [Set.Icc.coe_one]
  constructor
  · rintro ⟨-, ⟨-, h⟩⟩
    linarith
  · intro h
    have h5 := five_ge_of_six_ge hTS hRT hp hpq hle h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Both players accommodating blindly is never a Nash equilibrium.** Write `(s₁; s₂; s₃)` for
the strategy `⟨s₁, s₂, s₃⟩`. In `game R S T P p q` player 1 sees the partner's choice with
probability `p` and player 2 with probability `q`. Let `p, q ≥ 0`, `p + q ≤ 1` and `p ≤ q`, and
let the payoffs satisfy `S > T ≥ R` and `S > P`. Then both players playing `(0; 0; 1)` is not a
Nash equilibrium (`StrategicGame.IsNash`): player 1 gains by insisting blindly.

This is our derivation from the source's equation (1), not a statement of the source:
Proposition 4 of Unakafov et al. (2020) leaves this pair out of its lists of equilibria without
saying that it is none. -/
theorem not_isNash_accommodate_accommodate (hTS : T < S) (hRT : R ≤ T) (hPS : P < S)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hle : p ≤ q) :
    ¬ (game R S T P p q).IsNash ![⟨0, 0, 1⟩, ⟨0, 0, 1⟩] := by
  rw [isNash_iff hRT hPS.le hp hq]
  simp only [Set.Icc.coe_zero]
  rintro ⟨⟨h, -⟩, -⟩
  rcases hq.lt_or_eq with hq0 | rfl
  · have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p - q) (sub_nonneg.mpr hPS.le)
    have h3 := mul_pos hq0 (sub_pos.mpr hTS)
    linarith
  · have hp0 : p = 0 := le_antisymm hle hp
    subst hp0
    linarith

/- For all real `p`, `q`, `R`, `S`, `T`, `P`: against `(1; 0; 1)`, player 2's payoff from
`(x; 0; 1)` is `T + x (p (S - R) + q (T - R) - (T - R))`. -/
theorem expectedPayoff_blind_insist (p q : ℝ) (x : unitInterval) :
    expectedPayoff R S T P q p ⟨x, 0, 1⟩ ⟨1, 0, 1⟩ =
      T + x * (p * (S - R) + q * (T - R) - (T - R)) := by
  simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

/-- **When `p₁₂ (S - R) = (1 - p₂₁) (T - R)`, every strategy `(x; 0; 1)` of player 2 earns `T`
against `(1; 0; 1)`.** Write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩` and `E_{a,b}` for
`expectedPayoff R S T P a b`, the source's equation (1). For all real `p`, `q`, `R`, `S`, `T`,
`P` with `p (S - R) = (1 - q) (T - R)`, that is, with equality in the source's condition (6):
player 2, who sees the partner's choice with probability `q = p₂₁` while player 1 sees with
probability `p = p₁₂`, earns `E_{q,p} = T` against `(1; 0; 1)` with every strategy `(x; 0; 1)`,
`x ∈ [0, 1]`.

This is our derivation from the source's equation (1), not a statement of the source. -/
theorem expectedPayoff_blind_insist_of_eq (h : p * (S - R) = (1 - q) * (T - R))
    (x : unitInterval) : expectedPayoff R S T P q p ⟨x, 0, 1⟩ ⟨1, 0, 1⟩ = T := by
  rw [expectedPayoff_blind_insist]
  have : p * (S - R) + q * (T - R) - (T - R) = 0 := by linarith
  rw [this, mul_zero, add_zero]

/-- **Player 1's visibility is at most one half.** For real `p ≤ q` with `p + q ≤ 1`, such as
the visibilities `p₁₂ ≤ p₂₁` of a transparent game: `p ≤ 1 / 2` and `1 - p > 0`, so the
denominator `1 - p₁₂` of condition (5) is positive.

This is our derivation, not a statement of the source. -/
theorem le_half_of_le_of_add_le_one (hle : p ≤ q) (hpq : p + q ≤ 1) :
    p ≤ 1 / 2 ∧ 0 < 1 - p :=
  ⟨by linarith, by linarith⟩

/- For `p ≥ 0`, `p + q ≤ 1` and payoffs with `S > T > R`: condition (6) written with division,
`p / (1 - q) ≤ (T - R) / (S - R)`, is condition (6) written without it; at `q = 1`, where
`p = 0`, both hold. -/
private lemma six_div_iff (hTS : T < S) (hRT : R < T) (hp : 0 ≤ p) (hpq : p + q ≤ 1) :
    p / (1 - q) ≤ (T - R) / (S - R) ↔ p * (S - R) ≤ (1 - q) * (T - R) := by
  rcases (by linarith : (0 : ℝ) ≤ 1 - q).lt_or_eq with hq | hq
  · rw [div_le_div_iff₀ hq (by linarith)]
    constructor <;> intro h <;> linarith
  · have hp0 : p = 0 := by linarith
    rw [← hq, hp0, div_zero, zero_mul, zero_mul]
    exact ⟨fun _ => le_rfl, fun _ => div_nonneg (by linarith) (by linarith)⟩

end Pure

/-! ### The mixed equilibrium -/

section Mixed

variable {p q : ℝ}

/- For `p, q ≥ 0`, `p + q ≤ 1`, `p ≤ q`, payoffs with `S > T > R` and `S > P`, and condition (5)
in the form `q (S - R) ≤ (1 - p) (T - R)`: the strategies `(s¹₁; 0; 1)` and `(s²₁; 0; 1)` of
equation (7) have entries in `[0, 1]` and form a Nash equilibrium, and when (5) holds strictly,
`q (S - R) < (1 - p) (T - R)`, both blind entries lie strictly between `0` and `1`. -/
theorem exists_isNash_mixed (hTS : T < S) (hRT : R < T) (hPS : P < S) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hle : p ≤ q) (h5 : q * (S - R) ≤ (1 - p) * (T - R)) :
    ∃ x y : unitInterval,
      (x : ℝ) = ((1 - q) * (S - P) - p * (T - P)) / ((1 - p - q) * (T + S - P - R)) ∧
      (y : ℝ) = ((1 - p) * (S - P) - q * (T - P)) / ((1 - p - q) * (T + S - P - R)) ∧
      (game R S T P p q).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ∧
      (q * (S - R) < (1 - p) * (T - R) →
        0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧ 0 < (y : ℝ) ∧ (y : ℝ) < 1) := by
  -- Condition (5) forces `p + q < 1`, and then condition (6) holds too.
  have hr : 0 < 1 - p - q := by nlinarith
  have hd : 0 < (1 - p - q) * (T + S - P - R) := mul_pos hr (by linarith)
  have h6 := six_of_five hTS hRT hp hq hpq hle h5
  set x₀ := ((1 - q) * (S - P) - p * (T - P)) / ((1 - p - q) * (T + S - P - R))
  set y₀ := ((1 - p) * (S - P) - q * (T - P)) / ((1 - p - q) * (T + S - P - R))
  have hx : x₀ * ((1 - p - q) * (T + S - P - R)) = (1 - q) * (S - P) - p * (T - P) :=
    div_mul_cancel₀ _ hd.ne'
  have hy : y₀ * ((1 - p - q) * (T + S - P - R)) = (1 - p) * (S - P) - q * (T - P) :=
    div_mul_cancel₀ _ hd.ne'
  have hx0 : 0 ≤ x₀ := div_nonneg (by nlinarith) hd.le
  have hy0 : 0 ≤ y₀ := div_nonneg (by nlinarith) hd.le
  have hx1 : x₀ ≤ 1 := (div_le_one hd).mpr (by nlinarith)
  have hy1 : y₀ ≤ 1 := (div_le_one hd).mpr (by nlinarith)
  refine ⟨⟨x₀, hx0, hx1⟩, ⟨y₀, hy0, hy1⟩, rfl, rfl, ?_, fun h5s => ?_⟩
  swap
  · -- Strict (5) gives strict (6); then `y₀ < 1` and `x₀ < 1`, and both numerators are positive.
    have h6s : p * (S - R) < (1 - q) * (T - R) := by
      by_contra h
      have := five_ge_of_six_ge hTS hRT hp hpq hle (le_of_not_gt h)
      linarith
    exact ⟨div_pos (by nlinarith) hd, (div_lt_one hd).mpr (by nlinarith),
      div_pos (by nlinarith) hd, (div_lt_one hd).mpr (by nlinarith)⟩
  rw [isNash_iff hRT.le hPS.le hp hq]
  -- Each strategy makes the partner indifferent between insisting and accommodating blindly.
  have c₁ : (1 - p - q) * (y₀ * (R - T) + (1 - y₀) * (S - P)) + q * (S - T) = 0 := by
    linear_combination (-1 : ℝ) * hy
  have c₂ : (1 - q - p) * (x₀ * (R - T) + (1 - x₀) * (S - P)) + p * (S - T) = 0 := by
    linear_combination (-1 : ℝ) * hx
  simp only [c₁, c₂, mul_zero, le_refl, and_self]

/-- **Blind insisting probabilities that leave the partner indifferent lie strictly between `0`
and `1` when `p₂₁ / (1 - p₁₂) < (T - R) / (S - R)`.** Let player 1 see the partner's choice
with probability `p = p₁₂` and player 2 with probability `q = p₂₁`, with `p, q ≥ 0`, `p + q ≤ 1`
and `p ≤ q`; let the payoffs satisfy `S > T > R` and `S > P`; and let the source's condition (5)
hold strictly, `q / (1 - p) < (T - R) / (S - R)`. Then the probabilities with which each player,
insisting blindly, leaves the partner indifferent between insisting and accommodating blindly,
those of the source's equation (7),
`s¹₁ = ((1 - q) (S - P) - p (T - P)) / ((1 - p - q) (T + S - P - R))` and
`s²₁ = ((1 - p) (S - P) - q (T - P)) / ((1 - p - q) (T + S - P - R))`, both lie strictly between
`0` and `1`.

This is our derivation, not a statement of the source: Unakafov et al. (2020) call the
equilibrium of equation (7) mixed whenever (5) holds, but when (5) holds with equality `s²₁ = 1`,
and if moreover `p = q`, also `s¹₁ = 1`, so that the pair is pure. -/
theorem mixed_entries_mem_Ioo (hTS : T < S) (hRT : R < T) (hPS : P < S) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hle : p ≤ q) (h5 : q / (1 - p) < (T - R) / (S - R)) :
    0 < ((1 - q) * (S - P) - p * (T - P)) / ((1 - p - q) * (T + S - P - R)) ∧
      ((1 - q) * (S - P) - p * (T - P)) / ((1 - p - q) * (T + S - P - R)) < 1 ∧
      0 < ((1 - p) * (S - P) - q * (T - P)) / ((1 - p - q) * (T + S - P - R)) ∧
      ((1 - p) * (S - P) - q * (T - P)) / ((1 - p - q) * (T + S - P - R)) < 1 := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h5
  obtain ⟨x, y, hx, hy, -, hs⟩ :=
    exists_isNash_mixed hTS hRT hPS hp hq hpq hle (by linarith)
  rw [← hx, ← hy]
  exact hs (by linarith)

end Mixed

/-! ### The endpoint `p₁₂ = 0`, `p₂₁ = 1` -/

/-- **At the endpoint `p₁₂ = 0`, `p₂₁ = 1`, unreached strategy entries do not change the
payoffs.** Write `E_{a,b}` for `expectedPayoff R S T P a b`, the source's equation (1). For all
real `R`, `S`, `T`, `P`, when player 1 never sees the partner's choice and player 2 always does:
two strategy pairs `(s, s')` and `(t, t')` with the same first entry for player 1 and the same
second and third entries for player 2 give player 1 the same payoff `E_{0,1}` and player 2 the
same payoff `E_{1,0}`, that is, the same play.

This is our derivation from the source's equation (1), not a statement of the source, which
assumes both visibilities strictly between `0` and `1`. -/
theorem expectedPayoff_endpoint_eq {s s' t t' : Strategy} (h₁ : s.s₁ = t.s₁)
    (h₂ : s'.s₂ = t'.s₂) (h₃ : s'.s₃ = t'.s₃) :
    expectedPayoff R S T P 0 1 s s' = expectedPayoff R S T P 0 1 t t' ∧
      expectedPayoff R S T P 1 0 s' s = expectedPayoff R S T P 1 0 t' t := by
  constructor <;> simp only [expectedPayoff, h₁, h₂, h₃] <;> ring

/-- **At the endpoint `p₁₂ = 0`, `p₂₁ = 1`, Nash equilibria depend only on the reached entries.**
For all real `R`, `S`, `T`, `P`, in `game R S T P 0 1`, where player 1 never sees the partner's
choice and player 2 always does: two strategy pairs `σ` and `τ` that differ only in player 1's
second and third entries and in player 2's first entry are Nash equilibria
(`StrategicGame.IsNash`) together. There condition (6), `p₁₂ (S - R) ≤ (1 - p₂₁) (T - R)`,
holds with equality.

This is our derivation from the source's equation (1), not a statement of the source, which
assumes both visibilities strictly between `0` and `1`. -/
theorem isNash_endpoint_iff {σ τ : Fin 2 → Strategy} (h₁ : (σ 0).s₁ = (τ 0).s₁)
    (h₂ : (σ 1).s₂ = (τ 1).s₂) (h₃ : (σ 1).s₃ = (τ 1).s₃) :
    (game R S T P 0 1).IsNash σ ↔ (game R S T P 0 1).IsNash τ := by
  have e := expectedPayoff_endpoint_eq (R := R) (S := S) (T := T) (P := P) h₁ h₂ h₃
  have e₁ : ∀ u : Strategy,
      expectedPayoff R S T P 0 1 u (σ 1) = expectedPayoff R S T P 0 1 u (τ 1) :=
    fun u => (expectedPayoff_endpoint_eq (R := R) (S := S) (T := T) (P := P) rfl h₂ h₃).1
  have e₂ : ∀ u : Strategy,
      expectedPayoff R S T P 1 0 u (σ 0) = expectedPayoff R S T P 1 0 u (τ 0) :=
    fun u => (expectedPayoff_endpoint_eq (R := R) (S := S) (T := T) (P := P)
      (s' := u) (t' := u) h₁ rfl rfl).2
  rw [game_isNash_iff, game_isNash_iff, e.1, e.2]
  simp only [e₁, e₂]

/-! ### The payoffs `(S, T, R, P) = (4, 3, 2, 1)` at equal visibilities -/

section Example

variable {p : ℝ}

/- For real `c > 0` and `x ≤ 1`, `c ≤ x c` forces `x = 1`. -/
private lemma eq_one_of_pos {c x : ℝ} (hc : 0 < c) (h : c ≤ x * c) (hx : x ≤ 1) : x = 1 := by
  nlinarith

/- For real `c < 0` and `x ≥ 0`, `0 ≤ x c` forces `x = 0`. -/
private lemma eq_zero_of_neg {c x : ℝ} (hc : c < 0) (h : 0 ≤ x * c) (hx : 0 ≤ x) : x = 0 := by
  nlinarith

/- For the payoffs `(S, T, R, P) = (4, 3, 2, 1)`, both players seeing the partner's choice with
probability `p`, and `0 ≤ p < 1/3`: among the pairs `((x; 0; 1), (y; 0; 1))` with
`x, y ∈ [0, 1]`, the Nash equilibria are the two asymmetric pure pairs and the symmetric pair
with blind insisting probability `(3 - 5p) / (4 - 8p)`. -/
theorem example_isNash_iff_of_lt (hp : 0 ≤ p) (hp3 : p < 1 / 3) (x y : unitInterval) :
    (game 2 4 3 1 p p).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ↔
      (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
        ((x : ℝ) = (3 - 5 * p) / (4 - 8 * p) ∧ (y : ℝ) = (3 - 5 * p) / (4 - 8 * p)) := by
  rw [isNash_iff (by norm_num) (by norm_num) hp hp]
  have hk : 0 < 4 - 8 * p := by linarith
  set z := (3 - 5 * p) / (4 - 8 * p) with hz
  have hzk : z * (4 - 8 * p) = 3 - 5 * p := div_mul_cancel₀ _ hk.ne'
  have hz0 : 0 < z := div_pos (by linarith) hk
  have hz1 : z < 1 := (div_lt_one hk).mpr (by linarith)
  -- The gains from insisting blindly are `(4 - 8p) (z - y)` and `(4 - 8p) (z - x)`.
  have e₁ : (1 - p - p) * ((y : ℝ) * (2 - 3) + (1 - y) * (4 - 1)) + p * (4 - 3) =
      (4 - 8 * p) * (z - y) := by linear_combination (-1 : ℝ) * hzk
  have e₂ : (1 - p - p) * ((x : ℝ) * (2 - 3) + (1 - x) * (4 - 1)) + p * (4 - 3) =
      (4 - 8 * p) * (z - x) := by linear_combination (-1 : ℝ) * hzk
  rw [e₁, e₂]
  have hx0 := unitInterval.nonneg x
  have hx1 := unitInterval.le_one x
  have hy0 := unitInterval.nonneg y
  have hy1 := unitInterval.le_one y
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases lt_trichotomy (y : ℝ) z with hyz | hyz | hyz
    · have hx : (x : ℝ) = 1 := eq_one_of_pos (mul_pos hk (by linarith)) h1 hx1
      rw [hx] at h4
      have hy : (y : ℝ) = 0 := eq_zero_of_neg (mul_neg_of_pos_of_neg hk (by linarith)) h4 hy0
      exact Or.inl ⟨Set.Icc.coe_eq_one.mp hx, Set.Icc.coe_eq_zero.mp hy⟩
    · refine Or.inr (Or.inr ⟨?_, hyz⟩)
      rcases lt_trichotomy (x : ℝ) z with hxz | hxz | hxz
      · have := eq_one_of_pos (mul_pos hk (by linarith)) h3 hy1
        linarith
      · exact hxz
      · have := eq_zero_of_neg (mul_neg_of_pos_of_neg hk (by linarith)) h4 hy0
        linarith
    · have hx : (x : ℝ) = 0 := eq_zero_of_neg (mul_neg_of_pos_of_neg hk (by linarith)) h2 hx0
      rw [hx] at h3
      have hy : (y : ℝ) = 1 := eq_one_of_pos (mul_pos hk (by linarith)) h3 hy1
      exact Or.inr (Or.inl ⟨Set.Icc.coe_eq_zero.mp hx, Set.Icc.coe_eq_one.mp hy⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy⟩)
    · simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
      exact ⟨⟨by linarith, by nlinarith⟩, ⟨by nlinarith, by linarith⟩⟩
    · simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
      exact ⟨⟨by nlinarith, by linarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · rw [hx, hy]
      simp only [sub_self, mul_zero, le_refl, and_self]

/-- **For `(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = p < 1/3`, the symmetric insisting
probability `(3 - 5p) / (4 - 8p)` is strictly between `0` and `1`.** This holds for every real
`p < 1/3`. In the transparent anti-coordination game with these payoffs and both visibilities
`p`, `(3 - 5p) / (4 - 8p)` is the blind insisting probability of the symmetric equilibrium, as in
the source's Corollary 7.

This is our derivation, not a statement of the source: Corollary 7 of Unakafov et al. (2020)
gives this probability as `3/4 + p / (4 - 8p)` without bounding it. -/
theorem example_mixed_mem (hp3 : p < 1 / 3) :
    0 < (3 - 5 * p) / (4 - 8 * p) ∧ (3 - 5 * p) / (4 - 8 * p) < 1 := by
  have hk : 0 < 4 - 8 * p := by linarith
  exact ⟨div_pos (by linarith) hk, (div_lt_one hk).mpr (by linarith)⟩

/- For the payoffs `(S, T, R, P) = (4, 3, 2, 1)`, both players seeing the partner's choice with
probability `p`, and `1/3 < p ≤ 1/2`: among the pairs `((x; 0; 1), (y; 0; 1))` with
`x, y ∈ [0, 1]`, the only Nash equilibrium is that both insist blindly. -/
theorem example_isNash_iff_of_gt (hp3 : 1 / 3 < p) (hp2 : p ≤ 1 / 2) (x y : unitInterval) :
    (game 2 4 3 1 p p).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ↔ x = 1 ∧ y = 1 := by
  rw [isNash_iff (by norm_num) (by norm_num) (by linarith) (by linarith)]
  have hx0 := unitInterval.nonneg x
  have hx1 := unitInterval.le_one x
  have hy0 := unitInterval.nonneg y
  have hy1 := unitInterval.le_one y
  -- Both gains from insisting blindly are at least `3p - 1 > 0`.
  have c₁ : 0 < (1 - p - p) * ((y : ℝ) * (2 - 3) + (1 - y) * (4 - 1)) + p * (4 - 3) := by
    nlinarith
  have c₂ : 0 < (1 - p - p) * ((x : ℝ) * (2 - 3) + (1 - x) * (4 - 1)) + p * (4 - 3) := by
    nlinarith
  constructor
  · rintro ⟨⟨h1, -⟩, ⟨h3, -⟩⟩
    exact ⟨Set.Icc.coe_eq_one.mp (eq_one_of_pos c₁ h1 hx1),
      Set.Icc.coe_eq_one.mp (eq_one_of_pos c₂ h3 hy1)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [Set.Icc.coe_one] at c₁ c₂ ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Example

/-! ### The main result -/

/-- **Nash equilibria of the one-shot transparent anti-coordination game.**
Write `(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩`, whose entries are the probabilities of
`A₁` when not seeing the partner's choice, when seeing `A₁` and when seeing `A₂`, and `E_{a,b}`
for `expectedPayoff R S T P a b`, the source's equation (1), which is defined for all real `a`
and `b` and is the expected payoff of a player who sees the partner's choice with probability
`a` while the partner sees the player's with probability `b` when `a, b ≥ 0` and `a + b ≤ 1`. In
`game R S T P p₁₂ p₂₁` player 1 sees the partner's choice with probability `p₁₂` and earns
`E_{p₁₂,p₂₁}`, and player 2 sees it with probability `p₂₁` and earns `E_{p₂₁,p₁₂}`. Let the
payoffs satisfy `S > T > R` and `S > P`; this includes the anti-coordination game,
`S > T > R > P` with `A₁` insisting and `A₂` accommodating, the Hawk–Dove (Snowdrift) game,
`S > P > T > R`, and the Leader game, `S > T > P > R`.

* *Dominance*: for every `a ≥ 0` and every real `b`, each strategy `(s₁; s₂; s₃)` is dominated
  for `E_{a,b}` (`EvolutionaryGame.Dominates`) by `(s₁; 0; s₃)` and by `(s₁; s₂; 1)`.
* *Equilibria*: let `p₁₂, p₂₁ ≥ 0`, `p₁₂ + p₂₁ ≤ 1` and `p₁₂ ≤ p₂₁`. Among pairs of strategies
  of the form `(s₁; 0; 1)`: player 1 playing `(0; 0; 1)` and player 2 playing `(1; 0; 1)` is a
  Nash equilibrium (`StrategicGame.IsNash`) if and only if
  `p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R)` (condition (5)); player 1 playing `(1; 0; 1)` and
  player 2 playing `(0; 0; 1)` is one if and only if `p₁₂ / (1 - p₂₁) ≤ (T - R) / (S - R)`
  (condition (6)); and both playing `(1; 0; 1)` is one when (6) is not satisfied. Condition (5)
  implies (6). When (5) holds, there are `x, y ∈ [0, 1]` with
  `x = ((1 - p₂₁) (S - P) - p₁₂ (T - P)) / ((1 - p₁₂ - p₂₁) (T + S - P - R))` and
  `y = ((1 - p₁₂) (S - P) - p₂₁ (T - P)) / ((1 - p₁₂ - p₂₁) (T + S - P - R))` such that player
  1 playing `(x; 0; 1)` and player 2 playing `(y; 0; 1)` is also a Nash equilibrium.
* *Example*: for `(S, T, R, P) = (4, 3, 2, 1)` and `p₁₂ = p₂₁ = p`, among the pairs in which
  player 1 plays `(x; 0; 1)` and player 2 plays `(y; 0; 1)` with `x, y ∈ [0, 1]`: if
  `0 ≤ p < 1 / 3`, the Nash equilibria are those with `x = 1` and `y = 0`, with `x = 0` and
  `y = 1`, and with `x = y = (3 - 5p) / (4 - 8p)`; if `1 / 3 < p ≤ 1 / 2`, the only one is that
  with `x = y = 1`.

The source assumes `0 < p₁₂, p₂₁ < 1`, which the visibilities here include. It presents these
lists as all the Nash equilibria of the game; they are stated here among the strategies
`(s₁; 0; 1)`, as the source's proof of Lemma 6 takes them.

Source: A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf,
"Emergence and suppression of cooperation by action visibility in transparent games", PLoS
Comput. Biol. 16(1) (2020) e1007588, Methods: Lemma 5 (the dominance), Lemma 6 and Proposition
4 (the equilibria and equation (7)), Remark 1 (condition (5) implies (6)), Corollary 7 (the
example, for `p < 1 / 3` and `p > 1 / 3`; it also claims that both insisting blindly is the
only equilibrium at `p = 1 / 3`, where `((0; 0; 1), (1; 0; 1))` is one too) and Proposition 8
(the payoffs `S > T > R`, `S > P`). -/
theorem nash_equilibria_and_dominance (hTS : T < S) (hRT : R < T) (hPS : P < S) :
    (∀ a b : ℝ, 0 ≤ a → ∀ s : Strategy,
      EvolutionaryGame.Dominates (expectedPayoff R S T P a b) ⟨s.s₁, 0, s.s₃⟩ s ∧
        EvolutionaryGame.Dominates (expectedPayoff R S T P a b) ⟨s.s₁, s.s₂, 1⟩ s) ∧
    (∀ p₁₂ p₂₁ : ℝ, 0 ≤ p₁₂ → 0 ≤ p₂₁ → p₁₂ + p₂₁ ≤ 1 → p₁₂ ≤ p₂₁ →
      ((game R S T P p₁₂ p₂₁).IsNash ![⟨0, 0, 1⟩, ⟨1, 0, 1⟩] ↔
          p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R)) ∧
      ((game R S T P p₁₂ p₂₁).IsNash ![⟨1, 0, 1⟩, ⟨0, 0, 1⟩] ↔
          p₁₂ / (1 - p₂₁) ≤ (T - R) / (S - R)) ∧
      (¬ p₁₂ / (1 - p₂₁) ≤ (T - R) / (S - R) →
          (game R S T P p₁₂ p₂₁).IsNash ![⟨1, 0, 1⟩, ⟨1, 0, 1⟩]) ∧
      (p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R) → p₁₂ / (1 - p₂₁) ≤ (T - R) / (S - R)) ∧
      (p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R) →
        ∃ x y : unitInterval,
          (x : ℝ) = ((1 - p₂₁) * (S - P) - p₁₂ * (T - P)) /
            ((1 - p₁₂ - p₂₁) * (T + S - P - R)) ∧
          (y : ℝ) = ((1 - p₁₂) * (S - P) - p₂₁ * (T - P)) /
            ((1 - p₁₂ - p₂₁) * (T + S - P - R)) ∧
          (game R S T P p₁₂ p₂₁).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩])) ∧
    (∀ p : ℝ, 0 ≤ p → p < 1 / 3 → ∀ x y : unitInterval,
      (game 2 4 3 1 p p).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ↔
        (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
          ((x : ℝ) = (3 - 5 * p) / (4 - 8 * p) ∧ (y : ℝ) = (3 - 5 * p) / (4 - 8 * p))) ∧
    ∀ p : ℝ, 1 / 3 < p → p ≤ 1 / 2 → ∀ x y : unitInterval,
      (game 2 4 3 1 p p).IsNash ![⟨x, 0, 1⟩, ⟨y, 0, 1⟩] ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun a b ha s =>
      ⟨EvolutionaryGame.Dominates.of_forall_le (expectedPayoff_le_s₂_zero hRT.le ha b s),
        EvolutionaryGame.Dominates.of_forall_le (expectedPayoff_le_s₃_one hPS.le ha b s)⟩,
    fun p₁₂ p₂₁ hp hq hpq hle => ?_,
    fun p hp hp3 => example_isNash_iff_of_lt hp hp3,
    fun p hp3 hp2 => example_isNash_iff_of_gt hp3 hp2⟩
  have hp1 : 0 < 1 - p₁₂ := (le_half_of_le_of_add_le_one hle hpq).2
  have h5 : p₂₁ / (1 - p₁₂) ≤ (T - R) / (S - R) ↔ p₂₁ * (S - R) ≤ (1 - p₁₂) * (T - R) := by
    rw [div_le_div_iff₀ hp1 (by linarith)]
    constructor <;> intro h <;> linarith
  have h6 := six_div_iff hTS hRT hp hpq
  refine ⟨isNash_accommodate_insist_iff hTS hRT hPS hp hq hpq hle,
    (isNash_insist_accommodate_iff hTS hRT hPS hp hq hpq).trans h6.symm, fun h => ?_,
    fun h => h6.mpr (six_of_five hTS hRT hp hq hpq hle (h5.mp h)), fun h => ?_⟩
  · rw [h6, not_le] at h
    exact (isNash_insist_insist_iff hTS hRT hPS hp hq hpq hle).mpr h.le
  · obtain ⟨x, y, hx, hy, hN, -⟩ := exists_isNash_mixed hTS hRT hPS hp hq hpq hle (h5.mp h)
    exact ⟨x, y, hx, hy, hN⟩

end Domains.Biology.Dynamics.TransparentAntiCoordination
