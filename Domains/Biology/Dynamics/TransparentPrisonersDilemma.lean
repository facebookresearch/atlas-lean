/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TransparentGame
public import MathlibExt.GameTheory.EvolutionaryGame

/-!
# Nash equilibria of the one-shot transparent Prisoner's Dilemma

In the transparent Prisoner's Dilemma (Unakafov et al. 2020) the action `A₁` is cooperation,
`A₂` is defection, and the payoffs satisfy `T > R > P > S`. When both players see the
partner's choice with the same probability `p ∈ (0, 1/2]`, cooperating after seeing the
partner's choice never pays (the source's Lemma 1), the Nash equilibria are exactly the pairs
`((0; x; 0), (0; y; 0))` with `x, y ≤ (1 - p) / p * ((P - S) / (R - S))` (Proposition 2), all
of them mutual defection, and unconditional defection `(0; 0; 0)` is not evolutionarily stable,
as the variants `(0; x; 0)` earn the same payoffs. The relation between the blind cooperators
`(1; 0; 0)` and the defectors `(0; x; 0)` is decided by the bounds
`x ≤ (1 - p) / p * ((P - S) / (R - S))` (the source's condition (2)) and
`x ≤ 1 / p - 2 + (P - S) / (T - R)` (condition (3)), as in Proposition 3. With unequal reaction
times, cooperators `(1; 0; 0)` and defectors `(0; 0; 0)` are bistable exactly when the
cooperators see the defectors' choice with a probability above the bound of condition (4) (for
probabilities below `1`).

## Main results

* `nash_equilibria_and_invasion`: all of the above.
* `expectedPayoff_le_s₂_zero`, `expectedPayoff_le_s₃_zero`: the dominance lemma.
* `game_isNash_iff_exists`: the Nash equilibria; `game_payoff_eq_of_isNash`: their payoffs.
* `not_isEvolutionarilyStable_defector`: unconditional defection is not evolutionarily stable.
* `dominates_defector_cooperator_iff`, `dominates_cooperator_defector_iff`,
  `bistable_cooperator_defector_iff`, `coexist_cooperator_defector_iff`: blind cooperators
  against defectors.
* `bistable_typePayoff_iff`: cooperators and defectors with unequal reaction times.

## Implementation notes

Proposition 3 of the source says that `(1; 0; 0)` and `(0; x; 0)` coexist when condition (2)
holds and condition (3) does not, and that they are bistable when condition (3) holds and
condition (2) does not. By the source's own Definition 2 these two cases are the other way
round: when condition (2) holds strictly and condition (3) does not, against each of the two
strategies that strategy itself earns strictly more than the other one, so the two are
bistable; when condition (3) holds strictly and condition (2) does not, they coexist.
`nash_equilibria_and_invasion` states the relations that follow from Definition 2.

## References

* A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf, "Emergence
  and suppression of cooperation by action visibility in transparent games", PLoS Comput. Biol.
  16(1) (2020) e1007588, Methods: Lemma 1, Propositions 2–3 and conditions (2)–(4),
  <https://doi.org/10.1371/journal.pcbi.1007588>.
-/

@[expose] public section

open MathlibExt.GameTheory Domains.Biology.Dynamics.TransparentGame

namespace Domains.Biology.Dynamics.TransparentPrisonersDilemma

variable {R S T P p : ℝ}

/-! ### Payoffs at equal visibility

Here `(1; 0; 0)` is the blind cooperator, which cooperates when it does not see the partner's
choice and defects when it does, and `(0; x; 0)` is a defector, which defects unless it sees the
partner cooperate, and then cooperates with probability `x`. -/

/- The payoff against a partner that defects when not seeing and after seeing a defection. -/
theorem expectedPayoff_of_s₁_eq_zero_of_s₃_eq_zero (s s' : Strategy) (h₁ : (s'.s₁ : ℝ) = 0)
    (h₃ : (s'.s₃ : ℝ) = 0) :
    expectedPayoff R S T P p p s s' =
      P + s.s₁ * ((1 - p) * (S - P) + p * s'.s₂ * (R - S)) + p * s.s₃ * (S - P) := by
  simp only [expectedPayoff, h₁, h₃]
  ring

/- Cooperating after seeing the partner cooperate never pays (the source's Lemma 1). -/
theorem expectedPayoff_le_s₂_zero (hRT : R < T) (hp : 0 ≤ p) (s s' : Strategy) :
    expectedPayoff R S T P p p s s' ≤ expectedPayoff R S T P p p ⟨s.s₁, 0, s.s₃⟩ s' := by
  rw [expectedPayoff_update_s₂ s s' 0, Set.Icc.coe_zero]
  have := mul_nonneg (mul_nonneg (mul_nonneg hp (unitInterval.nonneg s'.s₁))
    (unitInterval.nonneg s.s₂)) (sub_nonneg.mpr hRT.le)
  linarith

/- Cooperating after seeing the partner defect never pays (the source's Lemma 1). -/
theorem expectedPayoff_le_s₃_zero (hSP : S < P) (hp : 0 ≤ p) (s s' : Strategy) :
    expectedPayoff R S T P p p s s' ≤ expectedPayoff R S T P p p ⟨s.s₁, s.s₂, 0⟩ s' := by
  rw [expectedPayoff_update_s₃ s s' 0, Set.Icc.coe_zero]
  have := mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr (unitInterval.le_one s'.s₁)))
    (unitInterval.nonneg s.s₃)) (sub_nonneg.mpr hSP.le)
  linarith

theorem expectedPayoff_defector_defector (x y : unitInterval) :
    expectedPayoff R S T P p p ⟨0, x, 0⟩ ⟨0, y, 0⟩ = P := by
  simp only [expectedPayoff, Set.Icc.coe_zero]
  ring

theorem expectedPayoff_cooperator_cooperator :
    expectedPayoff R S T P p p ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ = (1 - 2 * p) * R + p * (S + T) := by
  simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

theorem expectedPayoff_cooperator_defector (x : unitInterval) :
    expectedPayoff R S T P p p ⟨1, 0, 0⟩ ⟨0, x, 0⟩ =
      (1 - 2 * p) * S + p * (x * R + (1 - x) * S) + p * P := by
  simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

theorem expectedPayoff_defector_cooperator (x : unitInterval) :
    expectedPayoff R S T P p p ⟨0, x, 0⟩ ⟨1, 0, 0⟩ =
      (1 - 2 * p) * T + p * P + p * (x * R + (1 - x) * T) := by
  simp only [expectedPayoff, Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

/-! ### The bounds of conditions (2) and (3) -/

private lemma nashBound_eq :
    (1 - p) / p * ((P - S) / (R - S)) = (1 - p) * (P - S) / (p * (R - S)) :=
  div_mul_div_comm _ _ _ _

private lemma invasionBound_eq (hp : 0 < p) (hRT : R < T) :
    1 / p - 2 + (P - S) / (T - R) = ((1 - 2 * p) * (T - R) + p * (P - S)) / (p * (T - R)) := by
  have hp0 : p ≠ 0 := hp.ne'
  have hTR : T - R ≠ 0 := (sub_pos.mpr hRT).ne'
  field_simp

/-! ### Nash equilibria -/

/- In a pair of mutual best responses, neither strategy cooperates when not seeing. -/
private lemma s₁_eq_zero (hRT : R < T) (hPR : P < R) (hSP : S < P) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) {s s' : Strategy}
    (h : ∀ t, expectedPayoff R S T P p p t s' ≤ expectedPayoff R S T P p p s s')
    (h' : ∀ t, expectedPayoff R S T P p p t s ≤ expectedPayoff R S T P p p s' s) :
    (s.s₁ : ℝ) = 0 := by
  by_contra hne
  have ha : 0 < (s.s₁ : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hne)
  -- The partner's best response to `s` never cooperates after seeing a cooperation.
  have hb' : (s'.s₂ : ℝ) = 0 := by
    have h1 := h' ⟨s'.s₁, 0, s'.s₃⟩
    rw [expectedPayoff_update_s₂ s' s 0, Set.Icc.coe_zero] at h1
    have hk : 0 < p * s.s₁ * (T - R) := mul_pos (mul_pos hp ha) (sub_pos.mpr hRT)
    have hb := unitInterval.nonneg s'.s₂
    refine le_antisymm ?_ hb
    nlinarith
  -- Then switching to defection when not seeing strictly improves on `s`.
  have h2 := h ⟨0, s.s₂, s.s₃⟩
  rw [expectedPayoff_update_s₁ s s' 0, Set.Icc.coe_zero, hb'] at h2
  have ha' := unitInterval.nonneg s'.s₁
  have ha'1 := unitInterval.le_one s'.s₁
  have hc' := unitInterval.nonneg s'.s₃
  have h3 : (1 - 2 * p) * (s'.s₁ * (R - T) + (1 - s'.s₁) * (S - P)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have h4 : p * (0 * R + (1 - 0) * S - (s'.s₃ * T + (1 - s'.s₃) * P)) < 0 :=
    mul_neg_of_pos_of_neg hp (by nlinarith)
  have h5 := mul_neg_of_pos_of_neg ha (add_neg_of_nonpos_of_neg h3 h4)
  linarith

/- A best response to a partner that defects when not seeing never cooperates after seeing a
defection. -/
private lemma s₃_eq_zero (hSP : S < P) (hp : 0 < p) {s s' : Strategy}
    (h : ∀ t, expectedPayoff R S T P p p t s' ≤ expectedPayoff R S T P p p s s')
    (h₁ : (s'.s₁ : ℝ) = 0) : (s.s₃ : ℝ) = 0 := by
  have h1 := h ⟨s.s₁, s.s₂, 0⟩
  rw [expectedPayoff_update_s₃ s s' 0, Set.Icc.coe_zero, h₁] at h1
  have hk : 0 < p * (P - S) := mul_pos hp (sub_pos.mpr hSP)
  have hc := unitInterval.nonneg s.s₃
  refine le_antisymm ?_ hc
  nlinarith

/- Defecting is a best response to `(0; y; 0)` only if `y` satisfies condition (2). -/
private lemma s₂_le {s s' : Strategy}
    (h : ∀ t, expectedPayoff R S T P p p t s' ≤ expectedPayoff R S T P p p s s')
    (hs₁ : (s.s₁ : ℝ) = 0) (hs₃ : (s.s₃ : ℝ) = 0) (h₁ : (s'.s₁ : ℝ) = 0)
    (h₃ : (s'.s₃ : ℝ) = 0) : p * s'.s₂ * (R - S) ≤ (1 - p) * (P - S) := by
  have h1 := h ⟨1, 0, 0⟩
  rw [expectedPayoff_of_s₁_eq_zero_of_s₃_eq_zero _ _ h₁ h₃,
    expectedPayoff_of_s₁_eq_zero_of_s₃_eq_zero s _ h₁ h₃, hs₁, hs₃] at h1
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at h1
  linarith

/- The Nash equilibria of the transparent Prisoner's Dilemma (the source's Proposition 2). -/
theorem game_isNash_iff_exists (hRT : R < T) (hPR : P < R) (hSP : S < P) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (σ : Fin 2 → Strategy) :
    (game R S T P p p).IsNash σ ↔
      ∃ x y : unitInterval, σ 0 = ⟨0, x, 0⟩ ∧ σ 1 = ⟨0, y, 0⟩ ∧
        (x : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S)) ∧
        (y : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S)) := by
  have hk : 0 < p * (R - S) := mul_pos hp (by linarith)
  simp only [nashBound_eq, le_div_iff₀ hk]
  rw [game_isNash_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have a0 := s₁_eq_zero hRT hPR hSP hp hp2 h0 h1
    have a1 := s₁_eq_zero hRT hPR hSP hp hp2 h1 h0
    have c0 := s₃_eq_zero hSP hp h0 a1
    have c1 := s₃_eq_zero hSP hp h1 a0
    refine ⟨(σ 0).s₂, (σ 1).s₂, ?_, ?_, ?_, ?_⟩
    · ext
      · exact a0
      · rfl
      · exact c0
    · ext
      · exact a1
      · rfl
      · exact c1
    · have := s₂_le h1 a1 c1 a0 c0
      linarith
    · have := s₂_le h0 a0 c0 a1 c1
      linarith
  · rintro ⟨x, y, h0, h1, hx, hy⟩
    rw [h0, h1, expectedPayoff_defector_defector, expectedPayoff_defector_defector]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [expectedPayoff_of_s₁_eq_zero_of_s₃_eq_zero t _ Set.Icc.coe_zero Set.Icc.coe_zero]
      have h2 := mul_nonpos_of_nonneg_of_nonpos (unitInterval.nonneg t.s₁)
        (show (1 - p) * (S - P) + p * (y : ℝ) * (R - S) ≤ 0 by linarith)
      have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le (unitInterval.nonneg t.s₃))
        (show S - P ≤ 0 by linarith)
      dsimp only
      linarith
    · rw [expectedPayoff_of_s₁_eq_zero_of_s₃_eq_zero t _ Set.Icc.coe_zero Set.Icc.coe_zero]
      have h2 := mul_nonpos_of_nonneg_of_nonpos (unitInterval.nonneg t.s₁)
        (show (1 - p) * (S - P) + p * (x : ℝ) * (R - S) ≤ 0 by linarith)
      have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le (unitInterval.nonneg t.s₃))
        (show S - P ≤ 0 by linarith)
      dsimp only
      linarith

/- In every Nash equilibrium both players earn the mutual-defection payoff `P`. -/
theorem game_payoff_eq_of_isNash (hRT : R < T) (hPR : P < R) (hSP : S < P) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) {σ : Fin 2 → Strategy} (h : (game R S T P p p).IsNash σ) (i : Fin 2) :
    (game R S T P p p).payoff i σ = P := by
  obtain ⟨x, y, h0, h1, -, -⟩ := (game_isNash_iff_exists hRT hPR hSP hp hp2 σ).mp h
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [game_payoff_zero, h0, h1, expectedPayoff_defector_defector]
  · rw [game_payoff_one, h0, h1, expectedPayoff_defector_defector]

/- Unconditional defection is not evolutionarily stable: `(0; 1; 0)` earns as much against it
and against itself. -/
theorem not_isEvolutionarilyStable_defector :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (expectedPayoff R S T P p p) ⟨0, 0, 0⟩ := by
  intro hess
  have hne : (⟨0, 1, 0⟩ : Strategy) ≠ ⟨0, 0, 0⟩ := by
    intro h
    have := congrArg (fun s : Strategy => (s.s₂ : ℝ)) h
    norm_num at this
  rcases hess ⟨0, 1, 0⟩ hne with h | ⟨-, h⟩
  · rw [expectedPayoff_defector_defector, expectedPayoff_defector_defector] at h
    exact lt_irrefl _ h
  · rw [expectedPayoff_defector_defector, expectedPayoff_defector_defector] at h
    exact lt_irrefl _ h

/-! ### Blind cooperators against defectors (the source's Proposition 3, corrected) -/

theorem dominates_defector_cooperator_iff (hRT : R < T) (hPR : P < R) (hSP : S < P)
    (hp : 0 < p) (x : unitInterval) :
    EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨0, x, 0⟩ ⟨1, 0, 0⟩ ↔
      (x : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S)) ∧
        (x : ℝ) ≤ 1 / p - 2 + (P - S) / (T - R) := by
  have hkb : 0 < p * (R - S) := mul_pos hp (by linarith)
  have hkc : 0 < p * (T - R) := mul_pos hp (by linarith)
  rw [nashBound_eq, invasionBound_eq hp hRT, le_div_iff₀ hkb, le_div_iff₀ hkc,
    EvolutionaryGame.Dominates, expectedPayoff_cooperator_defector,
    expectedPayoff_defector_defector, expectedPayoff_cooperator_cooperator,
    expectedPayoff_defector_cooperator]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem dominates_cooperator_defector_iff (hRT : R < T) (hPR : P < R) (hSP : S < P)
    (hp : 0 < p) (x : unitInterval) :
    EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
      (1 - p) / p * ((P - S) / (R - S)) ≤ x ∧ 1 / p - 2 + (P - S) / (T - R) ≤ x := by
  have hkb : 0 < p * (R - S) := mul_pos hp (by linarith)
  have hkc : 0 < p * (T - R) := mul_pos hp (by linarith)
  rw [nashBound_eq, invasionBound_eq hp hRT, div_le_iff₀ hkb, div_le_iff₀ hkc,
    EvolutionaryGame.Dominates, expectedPayoff_cooperator_defector,
    expectedPayoff_defector_defector, expectedPayoff_cooperator_cooperator,
    expectedPayoff_defector_cooperator]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem bistable_cooperator_defector_iff (hRT : R < T) (hPR : P < R) (hSP : S < P)
    (hp : 0 < p) (x : unitInterval) :
    EvolutionaryGame.Bistable (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
      (x : ℝ) < (1 - p) / p * ((P - S) / (R - S)) ∧ 1 / p - 2 + (P - S) / (T - R) < x := by
  have hkb : 0 < p * (R - S) := mul_pos hp (by linarith)
  have hkc : 0 < p * (T - R) := mul_pos hp (by linarith)
  rw [nashBound_eq, invasionBound_eq hp hRT, lt_div_iff₀ hkb, div_lt_iff₀ hkc,
    EvolutionaryGame.Bistable, expectedPayoff_cooperator_defector,
    expectedPayoff_defector_defector, expectedPayoff_cooperator_cooperator,
    expectedPayoff_defector_cooperator]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem coexist_cooperator_defector_iff (hRT : R < T) (hPR : P < R) (hSP : S < P)
    (hp : 0 < p) (x : unitInterval) :
    EvolutionaryGame.Coexist (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
      (1 - p) / p * ((P - S) / (R - S)) < x ∧ (x : ℝ) < 1 / p - 2 + (P - S) / (T - R) := by
  have hkb : 0 < p * (R - S) := mul_pos hp (by linarith)
  have hkc : 0 < p * (T - R) := mul_pos hp (by linarith)
  rw [nashBound_eq, invasionBound_eq hp hRT, div_lt_iff₀ hkb, lt_div_iff₀ hkc,
    EvolutionaryGame.Coexist, expectedPayoff_cooperator_cooperator,
    expectedPayoff_defector_cooperator, expectedPayoff_defector_defector,
    expectedPayoff_cooperator_defector]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Unequal reaction times -/

private lemma typePayoff_values (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ) :
    typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]] 0 0 =
        (1 - 2 * p₁₁) * R + p₁₁ * (S + T) ∧
      typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]] 0 1 =
        (1 - p₁₂) * S + p₁₂ * P ∧
      typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]] 1 0 =
        (1 - p₁₂) * T + p₁₂ * P ∧
      typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]] 1 1 = P := by
  simp only [typePayoff, expectedPayoff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/- Cooperators `(1; 0; 0)` (type `0`) and defectors `(0; 0; 0)` (type `1`) are bistable exactly
when condition (4) holds, for `p₁₂ < 1`. -/
theorem bistable_typePayoff_iff (hRT : R < T) (hPR : P < R) (hSP : S < P)
    (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ) (h₁₂ : p₁₂ < 1) :
    EvolutionaryGame.Bistable
        (typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]]) 0 1 ↔
      (T - R) / (T - P) + (2 * R - S - T) / (T - P) * p₁₁ < p₁₂ := by
  have hTP : 0 < T - P := by linarith
  have hb : (T - R) / (T - P) + (2 * R - S - T) / (T - P) * p₁₁ =
      (T - R + (2 * R - S - T) * p₁₁) / (T - P) := by
    rw [div_mul_eq_mul_div, ← add_div]
  obtain ⟨h00, h01, h10, h11⟩ := typePayoff_values (R := R) (S := S) (T := T) (P := P)
    p₁₁ p₁₂ p₂₁ p₂₂
  rw [hb, div_lt_iff₀ hTP, EvolutionaryGame.Bistable, h00, h01, h10, h11]
  have hpos : 0 < (1 - p₁₂) * (P - S) := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨h, -⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-! ### The main result -/

/-- **Nash equilibria of the one-shot transparent Prisoner's Dilemma** (Unakafov et al. 2020,
Methods: Lemma 1, Propositions 2–3 and conditions (2)–(4)). Let the payoffs satisfy the
Prisoner's Dilemma ordering `T > R > P > S`, with `A₁` cooperation and `A₂` defection; write
`(s₁; s₂; s₃)` for the strategy `⟨s₁, s₂, s₃⟩`, and `E` for `expectedPayoff R S T P p p`, the
payoff when both players see the partner's choice with the same probability `p`. For every
`p` with `0 < p ≤ 1 / 2`:

* *dominance*: against every partner strategy, `(s₁; 0; s₃)` and `(s₁; s₂; 0)` earn at least
  as much as `(s₁; s₂; s₃)`, and each of them dominates `(s₁; s₂; s₃)`
  (`EvolutionaryGame.Dominates E`);
* *equilibria*: a strategy pair is a Nash equilibrium of `game R S T P p p` if and only if it is
  `((0; x; 0), (0; y; 0))` with `x ≤ (1 - p) / p * ((P - S) / (R - S))` and
  `y ≤ (1 - p) / p * ((P - S) / (R - S))`; in every Nash equilibrium both players earn the
  mutual-defection payoff `P`;
* unconditional defection `(0; 0; 0)` is not evolutionarily stable for `E`
  (`EvolutionaryGame.IsEvolutionarilyStable`): every `(0; x; 0)` earns as much as `(0; 0; 0)`
  against `(0; 0; 0)` and against `(0; x; 0)`;
* *defectors versus blind cooperators*: write `b = (1 - p) / p * ((P - S) / (R - S))` and
  `c = 1 / p - 2 + (P - S) / (T - R)`. For every `x ∈ [0, 1]`, `(0; x; 0)` dominates
  `(1; 0; 0)` if and only if `x ≤ b` and `x ≤ c`; `(1; 0; 0)` dominates `(0; x; 0)` if and
  only if `b ≤ x` and `c ≤ x`; the two are bistable (`EvolutionaryGame.Bistable E`) if and
  only if `x < b` and `c < x`; and they coexist (`EvolutionaryGame.Coexist E`) if and only if
  `b < x` and `x < c`.

Moreover, take a population of cooperators `(1; 0; 0)` (type `0`) and defectors `(0; 0; 0)`
(type `1`) with unequal reaction times, in which cooperators see each other's choice with
probability `p₁₁`, cooperators see the defectors' choice with probability `p₁₂`, defectors
see the cooperators' choice with probability `p₂₁`, and defectors see each other's choice with
probability `p₂₂` (`typePayoff`). If `0 ≤ p₁₁ ≤ 1 / 2` and `0 < p₂₁ < p₁₂ < 1`, then, whatever
`p₂₂`, the two types are bistable if and only if
`p₁₂ > (T - R) / (T - P) + (2 * R - S - T) / (T - P) * p₁₁`. For the payoffs
`(T, R, P, S) = (5, 3, 1, 0)` this condition reads `p₁₂ > 1 / 2 + 1 / 4 * p₁₁`, and under the
same assumptions the two types are bistable, so that cooperators resist invasion by
defectors, whenever `p₁₂ > 5 / 8`.

Proposition 3 of the source exchanges the bistable and the coexisting cases; the cases stated
here follow from its Definition 2. -/
theorem nash_equilibria_and_invasion (hRT : R < T) (hPR : P < R) (hSP : S < P) :
    (∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      (∀ s s' : Strategy,
        expectedPayoff R S T P p p s s' ≤ expectedPayoff R S T P p p ⟨s.s₁, 0, s.s₃⟩ s' ∧
          expectedPayoff R S T P p p s s' ≤ expectedPayoff R S T P p p ⟨s.s₁, s.s₂, 0⟩ s') ∧
      (∀ s : Strategy,
        EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨s.s₁, 0, s.s₃⟩ s ∧
          EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨s.s₁, s.s₂, 0⟩ s) ∧
      (∀ σ : Fin 2 → Strategy, (game R S T P p p).IsNash σ ↔
        ∃ x y : unitInterval, σ 0 = ⟨0, x, 0⟩ ∧ σ 1 = ⟨0, y, 0⟩ ∧
          (x : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S)) ∧
          (y : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S))) ∧
      (∀ σ : Fin 2 → Strategy, (game R S T P p p).IsNash σ →
        ∀ i, (game R S T P p p).payoff i σ = P) ∧
      ¬ EvolutionaryGame.IsEvolutionarilyStable (expectedPayoff R S T P p p) ⟨0, 0, 0⟩ ∧
      (∀ x : unitInterval,
        expectedPayoff R S T P p p ⟨0, x, 0⟩ ⟨0, 0, 0⟩ =
            expectedPayoff R S T P p p ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ∧
          expectedPayoff R S T P p p ⟨0, x, 0⟩ ⟨0, x, 0⟩ =
            expectedPayoff R S T P p p ⟨0, 0, 0⟩ ⟨0, x, 0⟩) ∧
      ∀ x : unitInterval,
        (EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨0, x, 0⟩ ⟨1, 0, 0⟩ ↔
          (x : ℝ) ≤ (1 - p) / p * ((P - S) / (R - S)) ∧
            (x : ℝ) ≤ 1 / p - 2 + (P - S) / (T - R)) ∧
        (EvolutionaryGame.Dominates (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
          (1 - p) / p * ((P - S) / (R - S)) ≤ x ∧ 1 / p - 2 + (P - S) / (T - R) ≤ x) ∧
        (EvolutionaryGame.Bistable (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
          (x : ℝ) < (1 - p) / p * ((P - S) / (R - S)) ∧ 1 / p - 2 + (P - S) / (T - R) < x) ∧
        (EvolutionaryGame.Coexist (expectedPayoff R S T P p p) ⟨1, 0, 0⟩ ⟨0, x, 0⟩ ↔
          (1 - p) / p * ((P - S) / (R - S)) < x ∧ (x : ℝ) < 1 / p - 2 + (P - S) / (T - R))) ∧
    (∀ p₁₁ p₁₂ p₂₁ p₂₂ : ℝ, 0 ≤ p₁₁ → p₁₁ ≤ 1 / 2 → 0 < p₂₁ → p₂₁ < p₁₂ → p₁₂ < 1 →
      (EvolutionaryGame.Bistable
          (typePayoff R S T P ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]]) 0 1 ↔
        (T - R) / (T - P) + (2 * R - S - T) / (T - P) * p₁₁ < p₁₂)) ∧
    ∀ p₁₁ p₁₂ p₂₁ p₂₂ : ℝ, 0 ≤ p₁₁ → p₁₁ ≤ 1 / 2 → 0 < p₂₁ → p₂₁ < p₁₂ → p₁₂ < 1 →
      (EvolutionaryGame.Bistable
          (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]]) 0 1 ↔
        1 / 2 + 1 / 4 * p₁₁ < p₁₂) ∧
      (5 / 8 < p₁₂ →
        EvolutionaryGame.Bistable
          (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]]) 0 1) := by
  have hstd (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ) (h₁₂ : p₁₂ < 1) :
      EvolutionaryGame.Bistable
          (typePayoff 3 0 5 1 ![⟨1, 0, 0⟩, ⟨0, 0, 0⟩] ![![p₁₁, p₁₂], ![p₂₁, p₂₂]]) 0 1 ↔
        1 / 2 + 1 / 4 * p₁₁ < p₁₂ := by
    rw [bistable_typePayoff_iff (by norm_num) (by norm_num) (by norm_num) p₁₁ p₁₂ p₂₁ p₂₂ h₁₂]
    have : ((5 : ℝ) - 3) / (5 - 1) + (2 * 3 - 0 - 5) / (5 - 1) * p₁₁ = 1 / 2 + 1 / 4 * p₁₁ := by
      norm_num
    rw [this]
  refine ⟨fun p hp hp2 => ⟨fun s s' => ⟨expectedPayoff_le_s₂_zero hRT hp.le s s',
      expectedPayoff_le_s₃_zero hSP hp.le s s'⟩,
    fun s => ⟨EvolutionaryGame.Dominates.of_forall_le (expectedPayoff_le_s₂_zero hRT hp.le s),
      EvolutionaryGame.Dominates.of_forall_le (expectedPayoff_le_s₃_zero hSP hp.le s)⟩,
    game_isNash_iff_exists hRT hPR hSP hp hp2,
    fun _ h => game_payoff_eq_of_isNash hRT hPR hSP hp hp2 h, not_isEvolutionarilyStable_defector,
    fun x => by simp only [expectedPayoff_defector_defector, and_self],
    fun x => ⟨dominates_defector_cooperator_iff hRT hPR hSP hp x,
      dominates_cooperator_defector_iff hRT hPR hSP hp x,
      bistable_cooperator_defector_iff hRT hPR hSP hp x,
      coexist_cooperator_defector_iff hRT hPR hSP hp x⟩⟩,
    fun p₁₁ p₁₂ p₂₁ p₂₂ _ _ _ _ h₁₂ => bistable_typePayoff_iff hRT hPR hSP p₁₁ p₁₂ p₂₁ p₂₂ h₁₂,
    fun p₁₁ p₁₂ p₂₁ p₂₂ _ h₁₁ _ _ h₁₂ =>
      ⟨hstd p₁₁ p₁₂ p₂₁ p₂₂ h₁₂, fun h => (hstd p₁₁ p₁₂ p₂₁ p₂₂ h₁₂).mpr (by linarith)⟩⟩

end Domains.Biology.Dynamics.TransparentPrisonersDilemma
