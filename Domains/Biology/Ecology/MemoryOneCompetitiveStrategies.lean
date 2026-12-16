/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MemoryOnePartnerStrategies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# Characterization of competitive and submissive memory-one strategies

In the repeated prisoner's dilemma with stage payoffs `T > R > P > S` and continuation probability
`0 < δ < 1`, player I's payoff is `π_I = v · g_I` and player II's is `π_II = v · g_II`, where
`v = discountedDist σ τ δ` is the discounted mean distribution of the outcomes `CC, CD, DC, DD`,
`g_I = (R, S, T, P)` and `g_II = (R, T, S, P)`, so that `π_I - π_II = (T - S) (v_DC - v_CD)`. A
strategy of player I is competitive (`IsCompetitive`) when `π_I ≥ π_II` and submissive
(`IsSubmissive`) when `π_I ≤ π_II`, whatever the co-player does.

The theorem `memoryOne_competitive_submissive` characterizes both classes among memory-one
strategies, by two test co-players and by inequalities on the strategy's entries. Each test
co-player gives two linear equations, the memory-one identity for each player, which with the
outcomes the co-player excludes determine the sign of `v_DC - v_CD`.

## References

* C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
  prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52, Section 3: Definition 3 (ii),
  Proposition 2 and the definition after it, and Proposition 3.
  https://doi.org/10.1016/j.geb.2015.05.005
-/

@[expose] public section

namespace Domains.Biology.Ecology.MemoryOneCompetitiveStrategies

open Matrix
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.MemoryOnePartnerStrategies (allD_dist dist_facts)

/-- **Competitive strategy in the iterated prisoner's dilemma.** Let $R, S, T, P$ be real stage
payoffs and $\delta$ a real number. In each round both players cooperate ($C$) or defect ($D$)
independently, and a behaviour strategy gives, for every round $t \ge 0$ and every history of the
outcomes of the earlier rounds, the probability of cooperating in round $t$; the outcomes
$CC, CD, DC, DD$ list the player's own action first. When player I uses the strategy $\sigma$ and
player II the strategy $\tau$, let $v_o(t)$ be the probability that round $t$ has outcome $o$, seen
from player I's side, and let $v$ be the discounted mean distribution of the outcomes,
$v_o = (1 - \delta) \sum_{t \ge 0} \delta^t v_o(t)$, where a series that does not converge
absolutely, which can happen only when $|\delta| \ge 1$, is read as $0$. Player I's payoff is
$\pi_{\mathrm I} = v \cdot g_{\mathrm I}$ with $g_{\mathrm I} = (R, S, T, P)$, and player II's is
$\pi_{\mathrm{II}} = v \cdot g_{\mathrm{II}}$ with $g_{\mathrm{II}} = (R, T, S, P)$, both over the
outcomes $CC, CD, DC, DD$. The strategy $\sigma$ of player I is competitive when
$\pi_{\mathrm{II}} \le \pi_{\mathrm I}$ for every strategy $\tau$ of player II.

Source: C. Hilbe, A. Traulsen and K. Sigmund, *Partners or rivals? Strategies for the iterated
prisoner's dilemma*, Games and Economic Behavior 92 (2015), 41–52, Definition 3 (ii). -/
def IsCompetitive (R S T P δ : ℝ) (σ : Strategy) : Prop :=
  ∀ τ : Strategy,
    discountedDist σ τ δ ⬝ᵥ payoffY R S T P ≤ discountedDist σ τ δ ⬝ᵥ payoffX R S T P

/-- **Submissive strategy in the iterated prisoner's dilemma.** Let $R, S, T, P$ be real stage
payoffs and $\delta$ a real number. In each round both players cooperate ($C$) or defect ($D$)
independently, and a behaviour strategy gives, for every round $t \ge 0$ and every history of the
outcomes of the earlier rounds, the probability of cooperating in round $t$; the outcomes
$CC, CD, DC, DD$ list the player's own action first. When player I uses the strategy $\sigma$ and
player II the strategy $\tau$, let $v_o(t)$ be the probability that round $t$ has outcome $o$, seen
from player I's side, and let $v$ be the discounted mean distribution of the outcomes,
$v_o = (1 - \delta) \sum_{t \ge 0} \delta^t v_o(t)$, where a series that does not converge
absolutely, which can happen only when $|\delta| \ge 1$, is read as $0$. Player I's payoff is
$\pi_{\mathrm I} = v \cdot g_{\mathrm I}$ with $g_{\mathrm I} = (R, S, T, P)$, and player II's is
$\pi_{\mathrm{II}} = v \cdot g_{\mathrm{II}}$ with $g_{\mathrm{II}} = (R, T, S, P)$, both over the
outcomes $CC, CD, DC, DD$. The strategy $\sigma$ of player I is submissive when
$\pi_{\mathrm I} \le \pi_{\mathrm{II}}$ for every strategy $\tau$ of player II.

Source: C. Hilbe, A. Traulsen and K. Sigmund, *Partners or rivals? Strategies for the iterated
prisoner's dilemma*, Games and Economic Behavior 92 (2015), 41–52, Section 3, the definition after
Proposition 2. -/
def IsSubmissive (R S T P δ : ℝ) (σ : Strategy) : Prop :=
  ∀ τ : Strategy,
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P ≤ discountedDist σ τ δ ⬝ᵥ payoffY R S T P

section Helpers

variable {δ : ℝ}

-- `π_I - π_II = (T - S) (v_DC - v_CD)`.
private lemma payoff_sub (R S T P : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ payoffX R S T P - v ⬝ᵥ payoffY R S T P = (T - S) * (v 2 - v 1) := by
  simp [dotProduct, Fin.sum_univ_four, payoffX, payoffY]
  ring

-- The memory-one identity of player I, written out entry by entry.
private lemma identity {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (τ : Strategy) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (δ * p 0 - 1) * discountedDist (memoryOne p p₀ hp hp₀) τ δ 0 +
      (δ * p 1 - 1) * discountedDist (memoryOne p p₀ hp hp₀) τ δ 1 +
      δ * p 2 * discountedDist (memoryOne p p₀ hp hp₀) τ δ 2 +
      δ * p 3 * discountedDist (memoryOne p p₀ hp hp₀) τ δ 3 = -(1 - δ) * p₀ := by
  have h := pTilde_smul_dotProduct_discountedDist hp hp₀ τ hδ₀ hδ₁
  have e0 : pTilde (δ • p) 0 = -1 + δ * p 0 := rfl
  have e1 : pTilde (δ • p) 1 = -1 + δ * p 1 := rfl
  have e2 : pTilde (δ • p) 2 = δ * p 2 := rfl
  have e3 : pTilde (δ • p) 3 = δ * p 3 := rfl
  simp only [dotProduct, Fin.sum_univ_four, e0, e1, e2, e3] at h
  linear_combination h

-- The memory-one identity of player II's memory-one strategy `(q; q₀)`, in player I's outcome
-- order, where `CD` and `DC` are exchanged.
private lemma identity_coplayer {q : Fin 4 → ℝ} {q₀ : ℝ} (hq : IsStrategy q)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (σ : Strategy) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (δ * q 0 - 1) * discountedDist σ (memoryOne q q₀ hq hq₀) δ 0 +
      (δ * q 1 - 1) * discountedDist σ (memoryOne q q₀ hq hq₀) δ 2 +
      δ * q 2 * discountedDist σ (memoryOne q q₀ hq hq₀) δ 1 +
      δ * q 3 * discountedDist σ (memoryOne q q₀ hq hq₀) δ 3 = -(1 - δ) * q₀ := by
  have h := identity hq hq₀ σ hδ₀ hδ₁
  have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simpa only [discountedDist_swap σ (memoryOne q q₀ hq hq₀), s0, s3, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using h

-- An outcome with weight zero after every history never occurs.
private lemma discountedDist_eq_zero {σ τ : Strategy} {o : Fin 4}
    (h : ∀ t (h : Fin t → Fin 4), stepProb σ τ t h o = 0) : discountedDist σ τ δ o = 0 := by
  simp [discountedDist_apply, outcomeDist, h]

-- An outcome that is certain in the first round has mean weight at least `1 - δ`.
private lemma one_sub_le_discountedDist {σ τ : Strategy} {o : Fin 4} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (h : stepProb σ τ 0 Fin.elim0 o = 1) : 1 - δ ≤ discountedDist σ τ δ o := by
  have h0 : outcomeDist σ τ 0 o = 1 := by
    simp only [outcomeDist, Finset.univ_unique, Finset.sum_singleton]
    rw [histProb_zero, one_mul, ← h]
    congr 1
  have hle := (summable_outcomeDist σ τ hδ₀ hδ₁ o).le_tsum 0
    fun t _ => mul_nonneg (pow_nonneg hδ₀ t) (outcomeDist_nonneg _ _ t o)
  simp only [pow_zero, one_mul, h0] at hle
  rw [discountedDist_apply]
  nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 - δ)]

-- AllC always cooperates, so only `CC` and `DC` occur.
private lemma allC_dist (σ : Strategy) :
    discountedDist σ (memoryOne ![1, 1, 1, 1] 1) δ 1 = 0 ∧
      discountedDist σ (memoryOne ![1, 1, 1, 1] 1) δ 3 = 0 := by
  have hcoop : ∀ t (h : Fin t → Fin 4), (memoryOne ![1, 1, 1, 1] 1).coop t h = 1 := by
    intro t h
    cases t with
    | zero => rfl
    | succ t =>
      rw [memoryOne_coop_succ]
      generalize h (Fin.last t) = a
      fin_cases a <;> rfl
  exact ⟨discountedDist_eq_zero fun t h => by simp [stepProb, hcoop],
    discountedDist_eq_zero fun t h => by simp [stepProb, hcoop]⟩

-- Against a memory-one strategy with `p₀ = p_DD = 0`, the co-player `(0, 0, 0, 1; 0)` never meets
-- mutual cooperation, and the first round is `DD`.
private lemma probe_competitive {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₀ : p₀ = 0) (hDD : p 3 = 0) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ 0 = 0 ∧
      1 - δ ≤ discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ 3 := by
  refine ⟨discountedDist_eq_zero fun t h => ?_, one_sub_le_discountedDist hδ₀ hδ₁ ?_⟩
  · cases t with
    | zero => simp [stepProb, memoryOne_coop_zero, h₀]
    | succ t =>
      simp only [stepProb, memoryOne_coop_succ, Function.comp_apply]
      generalize h (Fin.last t) = a
      fin_cases a <;> simp [hDD, Equiv.swap_apply_def]
  · simp [stepProb, memoryOne_coop_zero, h₀]

-- Against a memory-one strategy with `p₀ = p_CC = 1`, the co-player `(0, 1, 1, 1; 1)` never meets
-- mutual defection, and the first round is `CC`.
private lemma probe_submissive {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₀ : p₀ = 1) (hCC : p 0 = 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ 3 = 0 ∧
      1 - δ ≤ discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ 0 := by
  refine ⟨discountedDist_eq_zero fun t h => ?_, one_sub_le_discountedDist hδ₀ hδ₁ ?_⟩
  · cases t with
    | zero => simp [stepProb, memoryOne_coop_zero, h₀]
    | succ t =>
      simp only [stepProb, memoryOne_coop_succ, Function.comp_apply]
      generalize h (Fin.last t) = a
      fin_cases a <;> simp [hCC, Equiv.swap_apply_def]
  · simp [stepProb, memoryOne_coop_zero, h₀]

end Helpers

section MemoryOne

variable {R S T P δ : ℝ} {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p)
  (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)

-- Proposition 2: competitive memory-one strategies.
private lemma competitive_tfae (hST : S < T) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    List.TFAE [IsCompetitive R S T P δ (memoryOne p p₀ hp hp₀),
      discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ payoffY R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ
            payoffX R S T P ∧
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ ⬝ᵥ payoffY R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ ⬝ᵥ
            payoffX R S T P,
      p₀ = 0 ∧ p 3 = 0 ∧ δ * (p 1 + p 2) ≤ 1] := by
  obtain ⟨hp0l, hp0u⟩ := hp 0
  obtain ⟨hp1l, hp1u⟩ := hp 1
  obtain ⟨hp3l, -⟩ := hp 3
  have hTS := sub_pos.2 hST
  have h1 : 0 < 1 - δ * p 1 := by nlinarith [mul_le_mul_of_nonneg_left hp1u hδ₀.le]
  tfae_have 1 → 2 := fun h => ⟨h _, h _⟩
  tfae_have 2 → 3 := by
    rintro ⟨hallD, hprobe⟩
    -- Against AllD only `CD` and `DD` occur, and `π_I ≥ π_II` leaves only `DD`.
    have hcautious : p₀ = 0 ∧ p 3 = 0 := by
      obtain ⟨h0, h2⟩ := allD_dist (δ := δ) (memoryOne p p₀ hp hp₀)
      obtain ⟨hnn, hs⟩ :=
        dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) hδ₀.le hδ₁
      have hid := identity hp hp₀ (memoryOne ![0, 0, 0, 0] 0) hδ₀.le hδ₁
      have hsub := payoff_sub R S T P
        (discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ)
      set v := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ
      rw [h0, h2] at hs hid
      rw [h2] at hsub
      have hv1 : v 1 = 0 := le_antisymm (by nlinarith [mul_nonneg hTS.le (hnn 1)]) (hnn 1)
      rw [hv1] at hs hid
      have hv3 : v 3 = 1 := by linarith
      rw [hv3] at hid
      have hA : 0 ≤ δ * p 3 := mul_nonneg hδ₀.le hp3l
      have hB : 0 ≤ (1 - δ) * p₀ := mul_nonneg (by linarith) hp₀.1
      have h3 : δ * p 3 = 0 := by linarith
      have h0' : (1 - δ) * p₀ = 0 := by linarith
      exact ⟨(mul_eq_zero.1 h0').resolve_left (by linarith),
        (mul_eq_zero.1 h3).resolve_left hδ₀.ne'⟩
    obtain ⟨h₀, hDD⟩ := hcautious
    refine ⟨h₀, hDD, ?_⟩
    -- Against `(0, 0, 0, 1; 0)`: `CC` never occurs, `v_DC = δ v_DD > 0`, and
    -- `(1 - δ p_CD) v_CD = δ p_DC v_DC`.
    obtain ⟨hw0, hw3⟩ := probe_competitive hp hp₀ h₀ hDD hδ₀.le hδ₁
    have hid := identity hp hp₀ (memoryOne ![0, 0, 0, 1] 0) hδ₀.le hδ₁
    have hsub := payoff_sub R S T P
      (discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ)
    set w := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ
    have hid₂ : (δ * 0 - 1) * w 0 + (δ * 0 - 1) * w 2 + δ * 0 * w 1 + δ * 1 * w 3 =
        -(1 - δ) * 0 :=
      identity_coplayer (q := ![0, 0, 0, 1]) (q₀ := 0) _ _ (memoryOne p p₀ hp hp₀) hδ₀.le hδ₁
    rw [h₀, hDD, hw0] at hid
    rw [hw0] at hid₂
    have hw2 : 0 < w 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hw3 hδ₀.le, mul_pos hδ₀ (sub_pos.2 hδ₁)]
    have hw12 : w 1 ≤ w 2 := by
      by_contra! h
      nlinarith [mul_pos hTS (sub_pos.2 h)]
    by_contra! hcon
    nlinarith [mul_le_mul_of_nonneg_left hw12 h1.le,
      mul_pos (by linarith : 0 < δ * (p 1 + p 2) - 1) hw2]
  tfae_have 3 → 1 := by
    rintro ⟨h₀, hDD, hδp⟩ τ
    obtain ⟨hnn, -⟩ := dist_facts (memoryOne p p₀ hp hp₀) τ hδ₀.le hδ₁
    have hid := identity hp hp₀ τ hδ₀.le hδ₁
    have hsub := payoff_sub R S T P (discountedDist (memoryOne p p₀ hp hp₀) τ δ)
    set v := discountedDist (memoryOne p p₀ hp hp₀) τ δ
    rw [h₀, hDD] at hid
    -- `δ p_DC v_DC = (1 - δ p_CC) v_CC + (1 - δ p_CD) v_CD`, and `δ p_DC ≤ 1 - δ p_CD`.
    have hCC : 0 ≤ (1 - δ * p 0) * v 0 :=
      mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hp0u hδ₀.le]) (hnn 0)
    have hDC : δ * p 2 * v 2 ≤ (1 - δ * p 1) * v 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (hnn 2)
    have hmul : (1 - δ * p 1) * v 1 ≤ (1 - δ * p 1) * v 2 := by linarith
    have hv : v 1 ≤ v 2 := le_of_mul_le_mul_left hmul h1
    nlinarith [mul_nonneg hTS.le (sub_nonneg.2 hv)]
  tfae_finish

-- Proposition 3: submissive memory-one strategies, the mirror image of Proposition 2.
private lemma submissive_tfae (hST : S < T) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    List.TFAE [IsSubmissive R S T P δ (memoryOne p p₀ hp hp₀),
      discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ ⬝ᵥ payoffX R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ ⬝ᵥ
            payoffY R S T P ∧
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ ⬝ᵥ payoffX R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ ⬝ᵥ
            payoffY R S T P,
      p₀ = 1 ∧ p 0 = 1 ∧ δ * (1 - p 1) + δ * (1 - p 2) ≤ 1] := by
  obtain ⟨-, hp0u⟩ := hp 0
  obtain ⟨hp2l, -⟩ := hp 2
  obtain ⟨hp3l, -⟩ := hp 3
  have hTS := sub_pos.2 hST
  have h2 : 0 < 1 - δ * (1 - p 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - p 2 ≤ 1) hδ₀.le]
  tfae_have 1 → 2 := fun h => ⟨h _, h _⟩
  tfae_have 2 → 3 := by
    rintro ⟨hallC, hprobe⟩
    -- Against AllC only `CC` and `DC` occur, and `π_I ≤ π_II` leaves only `CC`.
    have hnice : p₀ = 1 ∧ p 0 = 1 := by
      obtain ⟨h1, h3⟩ := allC_dist (δ := δ) (memoryOne p p₀ hp hp₀)
      obtain ⟨hnn, hs⟩ :=
        dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) hδ₀.le hδ₁
      have hid := identity hp hp₀ (memoryOne ![1, 1, 1, 1] 1) hδ₀.le hδ₁
      have hsub := payoff_sub R S T P
        (discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ)
      set v := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ
      rw [h1, h3] at hs hid
      rw [h1] at hsub
      have hv2 : v 2 = 0 := le_antisymm (by nlinarith [mul_nonneg hTS.le (hnn 2)]) (hnn 2)
      rw [hv2] at hs hid
      have hv0 : v 0 = 1 := by linarith
      rw [hv0] at hid
      have hA : 0 ≤ δ * (1 - p 0) := mul_nonneg hδ₀.le (by linarith)
      have hB : 0 ≤ (1 - δ) * (1 - p₀) := mul_nonneg (by linarith) (by linarith [hp₀.2])
      have hA0 : δ * (1 - p 0) = 0 := by linarith
      have hB0 : (1 - δ) * (1 - p₀) = 0 := by linarith
      exact ⟨by linarith [(mul_eq_zero.1 hB0).resolve_left (by linarith)],
        by linarith [(mul_eq_zero.1 hA0).resolve_left hδ₀.ne']⟩
    obtain ⟨h₀, hCC⟩ := hnice
    refine ⟨h₀, hCC, ?_⟩
    -- Against `(0, 1, 1, 1; 1)`: `DD` never occurs, `v_CD = δ v_CC > 0`, and
    -- `(1 - δ (1 - p_DC)) v_DC = δ (1 - p_CD) v_CD`.
    obtain ⟨hw3, hw0⟩ := probe_submissive hp hp₀ h₀ hCC hδ₀.le hδ₁
    obtain ⟨-, hs⟩ :=
      dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) hδ₀.le hδ₁
    have hid := identity hp hp₀ (memoryOne ![0, 1, 1, 1] 1) hδ₀.le hδ₁
    have hsub := payoff_sub R S T P
      (discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ)
    set w := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ
    have hid₂ : (δ * 0 - 1) * w 0 + (δ * 1 - 1) * w 2 + δ * 1 * w 1 + δ * 1 * w 3 =
        -(1 - δ) * 1 :=
      identity_coplayer (q := ![0, 1, 1, 1]) (q₀ := 1) _ _ (memoryOne p p₀ hp hp₀) hδ₀.le hδ₁
    rw [h₀, hCC, hw3] at hid
    rw [hw3] at hid₂ hs
    have hw1 : w 1 = δ * w 0 := by linear_combination hid₂ + (1 - δ) * hs
    have hkey : (1 - δ * (1 - p 2)) * w 2 = δ * (1 - p 1) * w 1 := by
      linear_combination hid - (δ - 1) * hs
    have hw1pos : 0 < w 1 := by
      rw [hw1]
      nlinarith [mul_le_mul_of_nonneg_left hw0 hδ₀.le, mul_pos hδ₀ (sub_pos.2 hδ₁)]
    have hw21 : w 2 ≤ w 1 := by
      by_contra! h
      nlinarith [mul_pos hTS (sub_pos.2 h)]
    by_contra! hcon
    nlinarith [mul_le_mul_of_nonneg_left hw21 h2.le,
      mul_pos (by linarith : 0 < δ * (1 - p 1) + δ * (1 - p 2) - 1) hw1pos]
  tfae_have 3 → 1 := by
    rintro ⟨h₀, hCC, hδp⟩ τ
    obtain ⟨hnn, hs⟩ := dist_facts (memoryOne p p₀ hp hp₀) τ hδ₀.le hδ₁
    have hid := identity hp hp₀ τ hδ₀.le hδ₁
    have hsub := payoff_sub R S T P (discountedDist (memoryOne p p₀ hp hp₀) τ δ)
    set v := discountedDist (memoryOne p p₀ hp hp₀) τ δ
    rw [h₀, hCC] at hid
    -- `δ (1 - p_CD) v_CD = (1 - δ (1 - p_DC)) v_DC + (1 - δ (1 - p_DD)) v_DD`, and
    -- `δ (1 - p_CD) ≤ 1 - δ (1 - p_DC)`.
    have hkey : δ * (1 - p 1) * v 1 =
        (1 - δ * (1 - p 2)) * v 2 + (1 - δ * (1 - p 3)) * v 3 := by
      linear_combination (δ - 1) * hs - hid
    have hDD : 0 ≤ (1 - δ * (1 - p 3)) * v 3 :=
      mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - p 3 ≤ 1) hδ₀.le])
        (hnn 3)
    have hCD : δ * (1 - p 1) * v 1 ≤ (1 - δ * (1 - p 2)) * v 1 :=
      mul_le_mul_of_nonneg_right (by linarith) (hnn 1)
    have hmul : (1 - δ * (1 - p 2)) * v 2 ≤ (1 - δ * (1 - p 2)) * v 1 := by linarith
    have hv : v 2 ≤ v 1 := le_of_mul_le_mul_left hmul h2
    nlinarith [mul_nonneg hTS.le (sub_nonneg.2 hv)]
  tfae_finish

end MemoryOne

/-! ### The page's statement -/

/-- **Characterization of competitive and submissive memory-one strategies.** Let the real stage
payoffs satisfy $T > R > P > S$, and let $0 < \delta < 1$. In each round both players cooperate
($C$) or defect ($D$) independently, and a behaviour strategy gives, for every round $t \ge 0$ and
every history of the outcomes of the earlier rounds, the probability of cooperating in round $t$;
the outcomes $CC, CD, DC, DD$ list the player's own action first. When player I uses the strategy
$\sigma$ and player II the strategy $\tau$, let $v_o(t)$ be the probability that round $t$ has
outcome $o$, seen from player I's side, and let $v$ be the discounted mean distribution of the
outcomes, $v_o = (1 - \delta) \sum_{t \ge 0} \delta^t v_o(t)$. Player I's payoff is
$\pi_{\mathrm I} = v \cdot g_{\mathrm I}$ with $g_{\mathrm I} = (R, S, T, P)$, and player II's is
$\pi_{\mathrm{II}} = v \cdot g_{\mathrm{II}}$ with $g_{\mathrm{II}} = (R, T, S, P)$. A strategy of
player I is competitive if $\pi_{\mathrm I} \ge \pi_{\mathrm{II}}$, and submissive if
$\pi_{\mathrm I} \le \pi_{\mathrm{II}}$, whatever strategy player II uses. The memory-one strategy
$(p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$, with all five entries in $[0, 1]$, cooperates in round $0$
with probability $p_0$ and in round $t + 1$ with probability $p_o$, where $o$ is the outcome of
round $t$ seen from its own side.

0. For all strategies $\sigma$ and $\tau$,
   $\pi_{\mathrm I} - \pi_{\mathrm{II}} = (T - S)(v_{DC} - v_{CD})$.
1. (Competitive.) For a memory-one strategy $(p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ of player I, the
   following are equivalent: it is competitive; $\pi_{\mathrm I} \ge \pi_{\mathrm{II}}$ both when
   player II uses AllD $= (0, 0, 0, 0; 0)$ and when player II uses $(0, 0, 0, 1; 0)$; and
   $p_0 = p_{DD} = 0$ and $\delta (p_{CD} + p_{DC}) \le 1$.
2. (Submissive.) For a memory-one strategy $(p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ of player I, the
   following are equivalent: it is submissive; $\pi_{\mathrm I} \le \pi_{\mathrm{II}}$ both when
   player II uses AllC $= (1, 1, 1, 1; 1)$ and when player II uses $(0, 1, 1, 1; 1)$; and
   $p_0 = p_{CC} = 1$ and $\delta (1 - p_{CD}) + \delta (1 - p_{DC}) \le 1$.
3. In particular, a competitive memory-one strategy is cautious, never the first to cooperate:
   $p_0 = p_{DD} = 0$. A submissive memory-one strategy is nice, never the first to defect: after
   every history in which both players cooperated in every round, the empty history included, it
   cooperates with probability $1$.
4. AllD and Tit-for-Tat with $p_0 = 0$, the strategy $(1, 0, 1, 0; 0)$, are competitive.

Source: C. Hilbe, A. Traulsen and K. Sigmund, *Partners or rivals? Strategies for the iterated
prisoner's dilemma*, Games and Economic Behavior 92 (2015), 41–52: Section 2, Eqs. (3)–(5) (the
setting) and Lemma 1 (the memory-one identity, used in the proofs); Section 3: Definition 2 (nice
and cautious strategies), Definition 3 (ii) (competitive strategies) and the remark after it that
for $\delta < 1$ a competitive strategy is cautious (item 3, here for memory-one strategies),
Proposition 2 with its proof (item 1), the definition after it (submissive strategies) and
Proposition 3, which the paper states without proof (item 2). Propositions 2 and 3 are stated there
for a discount factor $\delta < 1$; here $0 < \delta < 1$. The proof of item 2 here is the mirror
image of that of Proposition 2, and items 3 and 4 follow from items 1 and 2. -/
theorem memoryOne_competitive_submissive {R S T P δ : ℝ} (hTR : R < T) (hRP : P < R)
    (hPS : S < P) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (∀ σ τ : Strategy, discountedDist σ τ δ ⬝ᵥ payoffX R S T P -
      discountedDist σ τ δ ⬝ᵥ payoffY R S T P =
        (T - S) * (discountedDist σ τ δ 2 - discountedDist σ τ δ 1)) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      List.TFAE [IsCompetitive R S T P δ (memoryOne p p₀ hp hp₀),
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ
            payoffY R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ
            payoffX R S T P ∧
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ ⬝ᵥ
            payoffY R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 1] 0) δ ⬝ᵥ
            payoffX R S T P,
        p₀ = 0 ∧ p 3 = 0 ∧ δ * (p 1 + p 2) ≤ 1]) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      List.TFAE [IsSubmissive R S T P δ (memoryOne p p₀ hp hp₀),
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ ⬝ᵥ
            payoffX R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![1, 1, 1, 1] 1) δ ⬝ᵥ
            payoffY R S T P ∧
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ ⬝ᵥ
            payoffX R S T P ≤
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 1) δ ⬝ᵥ
            payoffY R S T P,
        p₀ = 1 ∧ p 0 = 1 ∧ δ * (1 - p 1) + δ * (1 - p 2) ≤ 1]) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsCompetitive R S T P δ (memoryOne p p₀ hp hp₀) → p₀ = 0 ∧ p 3 = 0) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsSubmissive R S T P δ (memoryOne p p₀ hp hp₀) → IsNice (memoryOne p p₀ hp hp₀)) ∧
    IsCompetitive R S T P δ (memoryOne ![0, 0, 0, 0] 0) ∧
    IsCompetitive R S T P δ (memoryOne ![1, 0, 1, 0] 0) := by
  have hST : S < T := hPS.trans (hRP.trans hTR)
  refine ⟨fun σ τ => payoff_sub R S T P _, fun p p₀ hp hp₀ => competitive_tfae hp hp₀ hST hδ₀ hδ₁,
    fun p p₀ hp hp₀ => submissive_tfae hp hp₀ hST hδ₀ hδ₁, fun p p₀ hp hp₀ h => ?_,
    fun p p₀ hp hp₀ h => ?_, ?_, ?_⟩
  · obtain ⟨h₀, hDD, -⟩ := ((competitive_tfae hp hp₀ hST hδ₀ hδ₁).out 1 3).1 h
    exact ⟨h₀, hDD⟩
  · obtain ⟨h₀, hCC, -⟩ := ((submissive_tfae hp hp₀ hST hδ₀ hδ₁).out 1 3).1 h
    exact (isNice_memoryOne_iff hp hp₀).2 ⟨h₀, hCC⟩
  · have h : (0 : ℝ) = 0 ∧ (![0, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 ∧
        δ * ((![0, 0, 0, 0] : Fin 4 → ℝ) 1 + (![0, 0, 0, 0] : Fin 4 → ℝ) 2) ≤ 1 :=
      ⟨rfl, rfl, by norm_num⟩
    exact ((competitive_tfae _ _ hST hδ₀ hδ₁).out 1 3).2 h
  · have h : (0 : ℝ) = 0 ∧ (![1, 0, 1, 0] : Fin 4 → ℝ) 3 = 0 ∧
        δ * ((![1, 0, 1, 0] : Fin 4 → ℝ) 1 + (![1, 0, 1, 0] : Fin 4 → ℝ) 2) ≤ 1 :=
      ⟨rfl, rfl, by norm_num; linarith⟩
    exact ((competitive_tfae _ _ hST hδ₀ hδ₁).out 1 3).2 h

end Domains.Biology.Ecology.MemoryOneCompetitiveStrategies
