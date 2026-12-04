/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MultichannelGameDistribution
public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Partner strategies in linked multichannel donation games

PLACEHOLDER
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultichannelPartnerStrategies

open Finset Matrix
open Domains.Biology.Ecology.MultichannelGameDistribution
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

variable {m : ℕ}

/- The distribution of the outcome of game `k` in round `t`. -/
def channelDist (σ τ : Strategy m) (t : ℕ) (k : Fin m) (o : Fin 4) : ℝ :=
  ∑ ω, outcomeDist σ τ t ω * (if ω k = o then 1 else 0)

/-- **Co-player's round payoff in multichannel donation games.** In game `k` cooperation costs
`c k` and gives the co-player `b k`, so the one-round payoffs are `R = b k - c k`, `S = -c k`,
`T = b k`, `P = 0`. When player I uses `σ` and player II uses `τ`, `payoffTwo b c σ τ t` is player
II's expected payoff in round `t`, summed over the games: `∑ k, v_k · (R, T, S, P)`, where
`v_k` is the distribution of the outcome of game `k` in round `t` (`CC, CD, DC, DD`, seen from
player I) and `(R, T, S, P)` is player II's payoff vector `payoffY`.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Multichannel games", and Supplementary Note 2, Eqs. (12)–(13). -/
def payoffTwo (b c : Fin m → ℝ) (σ τ : Strategy m) (t : ℕ) : ℝ :=
  ∑ k, channelDist σ τ t k ⬝ᵥ payoffY (b k - c k) (-c k) (b k) 0

/- Player II's average payoff over the first `n` rounds. -/
noncomputable def avgPayoffTwo (b c : Fin m → ℝ) (σ τ : Strategy m) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, payoffTwo b c σ τ t

/- Player I's average cooperation rate in game `k` over the first `n` rounds. -/
noncomputable def avgCoopOne (σ τ : Strategy m) (k : Fin m) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, coopOne σ τ t k

/-- **Self-cooperative strategy in a multichannel game.** A strategy `σ` is self-cooperative in
every game when, for every game `k` and every `η > 0`, there is `ε₀ > 0` such that for every error
rate `0 < ε < ε₀` the average cooperation rate in game `k` of a player using `σ` against a player
using `σ`, both with implementation errors at rate `ε` (`withErrors`), over the first `n` rounds is
at least `1 - η` for all large `n`. As these rates are at most `1`, this says that the cooperation
rate of `σ` against itself in every game, the limit of its averages over the rounds, tends to `1`
as `ε → 0`; the lower limit is used, so the condition makes sense for every strategy.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Analytical results for reactive strategies", and Supplementary Note 3. -/
def IsSelfCooperative (σ : Strategy m) : Prop :=
  ∀ (k : Fin m) (η : ℝ), 0 < η → ∃ ε₀ > 0, ∀ ε : Set.Icc (0 : ℝ) 1, 0 < (ε : ℝ) → (ε : ℝ) < ε₀ →
    ∃ N, ∀ n ≥ N, 1 - η ≤ avgCoopOne (withErrors ε σ) (withErrors ε σ) k n

/-- **Nash equilibrium of multichannel donation games under rare errors.** A strategy `σ` is a Nash
equilibrium of the multichannel donation game with benefits `b` and costs `c` when no strategy
`τ`, of any complexity, does better against `σ` than `σ` itself in the limit of rare errors: for
every `τ` and every `η > 0` there is `ε₀ > 0` such that for every error rate `0 < ε < ε₀`, with
both players subject to implementation errors at rate `ε` (`withErrors`), there is a round `N`
after which every average payoff of player II using `τ` against player I using `σ`, over the first
`n ≥ N` rounds, is at most every average payoff of player II using `σ` against `σ`, over the
first `n' ≥ N` rounds, plus `η`. So the upper limit of the payoff of `τ` is at most the lower limit
of the payoff of `σ` against itself, up to an `η` that vanishes as `ε → 0`; payoffs are sums over
the games of the per-round payoffs `payoffTwo`, averaged over the rounds. As the game is symmetric
and player II reads the history from its own side, deviations of player I need no separate
condition.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Multichannel games" and "Analytical results for reactive strategies", and
Supplementary Note 3. -/
def IsNash (b c : Fin m → ℝ) (σ : Strategy m) : Prop :=
  ∀ (τ : Strategy m) (η : ℝ), 0 < η → ∃ ε₀ > 0, ∀ ε : Set.Icc (0 : ℝ) 1, 0 < (ε : ℝ) →
    (ε : ℝ) < ε₀ → ∃ N, ∀ n ≥ N, ∀ n' ≥ N,
      avgPayoffTwo b c (withErrors ε σ) (withErrors ε τ) n ≤
        avgPayoffTwo b c (withErrors ε σ) (withErrors ε σ) n' + η

/-- **Partner strategy in multichannel donation games.** A strategy is a partner when it is a Nash
equilibrium against every strategy (`IsNash`) and is self-cooperative in every game
(`IsSelfCooperative`).

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Analytical results for reactive strategies", and Supplementary Note 3, Definition. -/
def IsPartner (b c : Fin m → ℝ) (σ : Strategy m) : Prop :=
  IsNash b c σ ∧ IsSelfCooperative σ

/-! ### Payoffs and cooperation rates -/

section Payoffs

variable (σ τ : Strategy m)

theorem payoffTwo_eq (b c : Fin m → ℝ) (t : ℕ) :
    payoffTwo b c σ τ t = ∑ k, (b k * coopOne σ τ t k - c k * coopTwo σ τ t k) := by
  unfold payoffTwo
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dotProduct, Fin.sum_univ_four, payoffY, channelDist, coopOne, coopTwo,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [own, other]
  obtain ⟨o, ho⟩ : ∃ o, ω k = o := ⟨_, rfl⟩
  simp only [ho]
  fin_cases o <;> simp [actions] <;> ring

theorem coopOne_nonneg (t : ℕ) (k : Fin m) : 0 ≤ coopOne σ τ t k :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (outcomeDist_nonneg σ τ t ω) (by split_ifs <;> norm_num)

theorem coopOne_le_one (t : ℕ) (k : Fin m) : coopOne σ τ t k ≤ 1 := by
  rw [← sum_outcomeDist σ τ t]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := outcomeDist_nonneg σ τ t ω
  split_ifs <;> simp [this]

theorem coopTwo_nonneg (t : ℕ) (k : Fin m) : 0 ≤ coopTwo σ τ t k :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (outcomeDist_nonneg σ τ t ω) (by split_ifs <;> norm_num)

theorem coopTwo_le_one (t : ℕ) (k : Fin m) : coopTwo σ τ t k ≤ 1 := by
  rw [← sum_outcomeDist σ τ t]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := outcomeDist_nonneg σ τ t ω
  split_ifs <;> simp [this]

/- In self-play both players cooperate equally often. -/
theorem coopTwo_self (t : ℕ) (k : Fin m) : coopTwo σ σ t k = coopOne σ σ t k :=
  sum_outcomeDist_self_other σ t fun a => if a k then 1 else 0

/- In self-play, a player earns `∑ k, (b k - c k) γ_k` in a round, with `γ_k` the cooperation rate
in game `k`. -/
theorem payoffTwo_self (b c : Fin m → ℝ) (t : ℕ) :
    payoffTwo b c σ σ t = ∑ k, (b k - c k) * coopOne σ σ t k := by
  rw [payoffTwo_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coopTwo_self]
  ring

theorem avgPayoffTwo_self (b c : Fin m → ℝ) (n : ℕ) :
    avgPayoffTwo b c σ σ n = ∑ k, (b k - c k) * avgCoopOne σ σ k n := by
  simp only [avgPayoffTwo, avgCoopOne, payoffTwo_self]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem avgCoopOne_le_one (k : Fin m) (n : ℕ) : avgCoopOne σ τ k n ≤ 1 := by
  unfold avgCoopOne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : ∑ t ∈ range n, coopOne σ τ t k ≤ n := by
      calc ∑ t ∈ range n, coopOne σ τ t k ≤ ∑ _t ∈ range n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => coopOne_le_one σ τ t k
        _ = n := by simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    linarith

/- With `c ≤ b`, self-play earns at most `∑ k, (b k - c k)` on average. -/
theorem avgPayoffTwo_self_le {b c : Fin m → ℝ} (hcb : ∀ k, c k ≤ b k) (n : ℕ) :
    avgPayoffTwo b c σ σ n ≤ ∑ k, (b k - c k) := by
  rw [avgPayoffTwo_self]
  refine Finset.sum_le_sum fun k _ => ?_
  have := avgCoopOne_le_one σ σ k n
  nlinarith [hcb k]

theorem neg_sum_le_payoffTwo {b c : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k) (t : ℕ) :
    -∑ k, c k ≤ payoffTwo b c σ τ t := by
  rw [payoffTwo_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith [coopOne_nonneg σ τ t k, coopTwo_le_one σ τ t k, hb k, hc k]

end Payoffs

/-! ### Against a reactive strategy -/

section Reactive

variable {p : Fin m → (Fin m → Bool) → ℝ} {p₀ : Fin m → ℝ}
  {hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1} {hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1}

/- The total payoff of any co-player against a reactive strategy over the first `n` rounds is at
most `n M + ∑ k, b k` when `∑ k, (b k p k a - c k e_k a) ≤ M` for every profile `a`: the
telescoping behind Akin's lemma. -/
theorem sum_payoffTwo_reactive_le {b c : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (τ : Strategy m) {M : ℝ}
    (hM : ∀ a : Fin m → Bool, ∑ k, (b k * p k a - c k * (if a k then 1 else 0)) ≤ M) (n : ℕ) :
    ∑ t ∈ range n, payoffTwo b c (reactive p p₀ hp hp₀) τ t ≤ n * M + ∑ k, b k := by
  set σ := reactive p p₀ hp hp₀
  have hstep : ∀ t, ∑ k, (b k * coopOne σ τ (t + 1) k - c k * coopTwo σ τ t k) ≤ M := by
    intro t
    have e : ∑ k, (b k * coopOne σ τ (t + 1) k - c k * coopTwo σ τ t k) =
        ∑ ω, outcomeDist σ τ t ω *
          ∑ k, (b k * p k (other ω) - c k * (if other ω k then 1 else 0)) := by
      simp only [σ, coopOne_reactive_succ, coopTwo, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    calc ∑ ω, outcomeDist σ τ t ω *
          ∑ k, (b k * p k (other ω) - c k * (if other ω k then 1 else 0))
        ≤ ∑ ω, outcomeDist σ τ t ω * M :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hM _) (outcomeDist_nonneg σ τ t ω)
      _ = M := by rw [← Finset.sum_mul, sum_outcomeDist, one_mul]
  have htel : ∀ k, ∑ t ∈ range n, coopOne σ τ t k =
      ∑ t ∈ range n, coopOne σ τ (t + 1) k + coopOne σ τ 0 k - coopOne σ τ n k := by
    intro k
    have h1 := Finset.sum_range_succ' (fun t => coopOne σ τ t k) n
    have h2 := Finset.sum_range_succ (fun t => coopOne σ τ t k) n
    linarith
  have e1 : ∑ t ∈ range n, payoffTwo b c σ τ t = ∑ k, (b k * ∑ t ∈ range n, coopOne σ τ t k -
      c k * ∑ t ∈ range n, coopTwo σ τ t k) := by
    simp only [payoffTwo_eq]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e2 : ∑ t ∈ range n, ∑ k, (b k * coopOne σ τ (t + 1) k - c k * coopTwo σ τ t k) =
      ∑ k, (b k * ∑ t ∈ range n, coopOne σ τ (t + 1) k - c k * ∑ t ∈ range n, coopTwo σ τ t k) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ t ∈ range n, ∑ k, (b k * coopOne σ τ (t + 1) k - c k * coopTwo σ τ t k) ≤
      n * M := by
    calc _ ≤ ∑ _t ∈ range n, M := Finset.sum_le_sum fun t _ => hstep t
      _ = n * M := by simp
  have hb0 : ∑ k, b k * (coopOne σ τ 0 k - coopOne σ τ n k) ≤ ∑ k, b k := by
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [coopOne_le_one σ τ 0 k, coopOne_nonneg σ τ n k, hb k]
  have key : ∑ t ∈ range n, payoffTwo b c σ τ t =
      ∑ t ∈ range n, ∑ k, (b k * coopOne σ τ (t + 1) k - c k * coopTwo σ τ t k) +
        ∑ k, b k * (coopOne σ τ 0 k - coopOne σ τ n k) := by
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [htel k]
    ring
  linarith

end Reactive

section Partner

variable {p : Fin m → (Fin m → Bool) → ℝ} {p₀ : Fin m → ℝ}
  {hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1} {hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1}

/-! ### Error bounds -/

theorem perturb_le_add {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    perturb ε q ≤ q + ε := by
  unfold perturb
  nlinarith [hq.1]

theorem sub_le_perturb {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q - ε ≤ perturb ε q := by
  unfold perturb
  nlinarith [hq.2]

theorem le_perturb_of_le {ε q x : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hxq : x ≤ q)
    (hx : x ≤ 1 / 2) : x ≤ perturb ε q := by
  unfold perturb
  rcases le_or_gt q (1 / 2) with h | h
  · nlinarith
  · nlinarith

theorem perturb_one (ε : ℝ) : perturb ε 1 = 1 - ε := by
  unfold perturb
  ring

/- Bernoulli's inequality for `(1 - ε) ^ n`. -/
theorem one_sub_mul_le_pow {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) : 1 - n * ε ≤ (1 - ε) ^ n := by
  have := one_add_mul_le_pow (a := -ε) (by linarith) n
  simpa [sub_eq_add_neg] using this

/-! ### Necessity: the constant deviations -/

theorem indicator_mem (x : Bool) : (if x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  cases x <;> simp

/- The strategy that plays the profile `a` in every round. -/
def constProfile (a : Fin m → Bool) : Strategy m :=
  reactive (fun k _ => if a k then 1 else 0) (fun k => if a k then 1 else 0)
    (fun k _ => indicator_mem (a k)) (fun k => indicator_mem (a k))

/- Against the profile `a` played with errors, a reactive strategy with errors gives the co-player
at least `∑ k, (b k p k a - c k e_k a) - ε ∑ k, (b k (m + 1) + c k)` in every round after the
first. -/
theorem payoffTwo_constProfile_succ_ge {b c : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (a : Fin m → Bool) (ε : Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ∑ k, (b k * p k a - c k * (if a k then 1 else 0)) - ε * ∑ k, (b k * (m + 1) + c k) ≤
      payoffTwo b c (withErrors ε (reactive p p₀ hp hp₀)) (withErrors ε (constProfile a))
        (t + 1) := by
  obtain ⟨ε, hε₀, hε₁⟩ := ε
  set r : Fin m → ℝ := fun k => perturb ε (if a k then 1 else 0) with hr
  have hrmem : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1 := fun k => perturb_mem ⟨hε₀, hε₁⟩ (indicator_mem _)
  rw [constProfile, withErrors_reactive, withErrors_reactive, payoffTwo_eq]
  set σ' := reactive (fun k a => perturb ε (p k a)) (fun k => perturb ε (p₀ k))
    (fun k a => perturb_mem ⟨hε₀, hε₁⟩ (hp k a)) (fun k => perturb_mem ⟨hε₀, hε₁⟩ (hp₀ k))
  set τ' := reactive (fun k (_ : Fin m → Bool) => perturb ε (if a k then 1 else 0))
    (fun k => perturb ε (if a k then 1 else 0))
    (fun k _ => perturb_mem ⟨hε₀, hε₁⟩ (indicator_mem (a k)))
    (fun k => perturb_mem ⟨hε₀, hε₁⟩ (indicator_mem (a k)))
  have hplay : ∀ t h, τ'.play t h = productProb r := by
    intro t h
    funext x
    cases t <;> rfl
  have hprod : productProb r a = (1 - ε) ^ m := by
    have : ∀ k, bern (r k) (a k) = 1 - ε := by
      intro k
      rcases h : a k with _ | _ <;> simp [r, bern, perturb, h]
    simp [productProb, this]
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : coopOne σ' τ' (t + 1) k = ∑ x, productProb r x * perturb ε (p k x) := by
    rw [coopOne_reactive_succ]
    exact sum_outcomeDist_other_of_const σ' τ' hplay t fun x => perturb ε (p k x)
  have h2 : coopTwo σ' τ' (t + 1) k = r k := by
    unfold coopTwo
    rw [sum_outcomeDist_other_of_const σ' τ' hplay (t + 1) fun x => if x k then 1 else 0]
    exact sum_productProb_mul_ite r k
  have hq := perturb_mem ⟨hε₀, hε₁⟩ (hp k a)
  have h3 : productProb r a * perturb ε (p k a) ≤ coopOne σ' τ' (t + 1) k := by
    rw [h1]
    exact Finset.single_le_sum (f := fun x => productProb r x * perturb ε (p k x))
      (fun x _ => mul_nonneg (productProb_nonneg hrmem x) (perturb_mem ⟨hε₀, hε₁⟩ (hp k x)).1)
      (Finset.mem_univ a)
  rw [hprod] at h3
  have hbern := one_sub_mul_le_pow hε₁ m
  have h4 : perturb ε (p k a) - m * ε ≤ (1 - ε) ^ m * perturb ε (p k a) := by
    nlinarith [mul_le_mul_of_nonneg_right hbern hq.1,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hε₀) (sub_nonneg.2 hq.2)]
  have h5 := sub_le_perturb hε₀ (hp k a)
  have h6 : r k ≤ (if a k then 1 else 0) + ε := perturb_le_add hε₀ (indicator_mem _)
  rw [h2]
  have hbk := hb k
  have hck := hc k
  nlinarith [mul_le_mul_of_nonneg_left (show p k a - (m + 1) * ε ≤ coopOne σ' τ' (t + 1) k by
    linarith) hbk, mul_le_mul_of_nonneg_left h6 hck]

/- **Necessity.** If a reactive strategy is a Nash equilibrium, then
`∑ k, c k (1 - e_k a) ≤ ∑ k, b k (1 - p k a)` for every profile `a`: otherwise the co-player who
always plays `a` earns more than the strategy against itself. -/
theorem condition_of_isNash {b c : Fin m → ℝ} (hc : ∀ k, 0 < c k) (hcb : ∀ k, c k < b k)
    (hN : IsNash b c (reactive p p₀ hp hp₀)) (a : Fin m → Bool) :
    ∑ k, c k * (1 - (if a k then 1 else 0)) ≤ ∑ k, b k * (1 - p k a) := by
  by_contra hlt
  rw [not_le] at hlt
  have hb : ∀ k, 0 ≤ b k := fun k => (hc k).le.trans (hcb k).le
  have hc' : ∀ k, 0 ≤ c k := fun k => (hc k).le
  set L := ∑ k, (b k * p k a - c k * (if a k then 1 else 0)) with hL
  set S := ∑ k, (b k - c k) with hS
  set K := ∑ k, (b k * (m + 1) + c k) with hK
  set C := ∑ k, c k with hC
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ => by have := hb k; have := hc' k; positivity
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => hc' k
  have hD : 0 < L - S := by
    have e : L - S = ∑ k, c k * (1 - (if a k then 1 else 0)) - ∑ k, b k * (1 - p k a) := by
      simp only [hL, hS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  obtain ⟨ε₀, hε₀, hε⟩ := hN (constProfile a) ((L - S) / 4) (by linarith)
  set ε : ℝ := min (ε₀ / 2) (min ((L - S) / (8 * (K + 1))) (1 / 2)) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hεK : ε * K ≤ (L - S) / 8 := by
    have h1 : ε ≤ (L - S) / (8 * (K + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε * (K + 1) ≤ (L - S) / 8 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (K + 1))] at h1
      linarith
    nlinarith
  obtain ⟨N, hNn⟩ := hε ⟨ε, hεpos.le, hε1⟩ hεpos hεlt
  set B := |L| + K + C + 1 with hB
  have hB0 : 0 < B := by positivity
  set n := max N (⌈8 * B / (L - S)⌉₊ + 1) with hn
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hBn : B / n ≤ (L - S) / 8 := by
    have h1 : 8 * B / (L - S) < n := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _)
    rw [div_lt_iff₀ hD] at h1
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hstep := payoffTwo_constProfile_succ_ge (p₀ := p₀) (hp := hp) (hp₀ := hp₀) hb hc' a
    ⟨ε, hεpos.le, hε1⟩
  have hlow : L - ε * K - B / n ≤ avgPayoffTwo b c (withErrors ⟨ε, hεpos.le, hε1⟩
      (reactive p p₀ hp hp₀)) (withErrors ⟨ε, hεpos.le, hε1⟩ (constProfile a)) n := by
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
    unfold avgPayoffTwo
    rw [le_inv_mul_iff₀ hnpos, hn₀, Finset.sum_range_succ']
    have h0 := neg_sum_le_payoffTwo (withErrors ⟨ε, hεpos.le, hε1⟩ (reactive p p₀ hp hp₀))
      (withErrors ⟨ε, hεpos.le, hε1⟩ (constProfile a)) hb hc' 0
    have hs : ∑ t ∈ range n₀, (L - ε * K) ≤ ∑ t ∈ range n₀, payoffTwo b c
        (withErrors ⟨ε, hεpos.le, hε1⟩ (reactive p p₀ hp hp₀))
        (withErrors ⟨ε, hεpos.le, hε1⟩ (constProfile a)) (t + 1) :=
      Finset.sum_le_sum fun t _ => hstep t
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hLabs : L ≤ |L| := le_abs_self L
    have e : ((n₀ + 1 : ℕ) : ℝ) * (L - ε * K - B / ((n₀ + 1 : ℕ) : ℝ)) =
        ((n₀ + 1 : ℕ) : ℝ) * (L - ε * K) - B := by
      field_simp
    rw [e]
    push_cast at hs ⊢
    nlinarith
  have hup := avgPayoffTwo_self_le (withErrors ⟨ε, hεpos.le, hε1⟩ (reactive p p₀ hp hp₀))
    (fun k => (hcb k).le) n
  have := hNn n hnN n hnN
  linarith

/-! ### Sufficiency -/

private theorem exists_pos_le_all (f : Fin m → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty (Fin m) with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty f,
      (Finset.lt_inf'_iff _).2 fun i _ => hf i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

/- Self-cooperation holds uniformly over the finitely many games. -/
theorem IsSelfCooperative.uniform {σ : Strategy m} (hσ : IsSelfCooperative σ) {η : ℝ}
    (hη : 0 < η) : ∃ ε₀ > 0, ∀ ε : Set.Icc (0 : ℝ) 1, 0 < (ε : ℝ) → (ε : ℝ) < ε₀ →
      ∃ N, ∀ n ≥ N, ∀ k, 1 - η ≤ avgCoopOne (withErrors ε σ) (withErrors ε σ) k n := by
  choose εf hεf hN using fun k => hσ k η hη
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_le_all εf hεf
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  choose Nf hNf using fun k => hN k ε h0 (lt_of_lt_of_le h1 (hle k))
  exact ⟨Finset.univ.sup Nf, fun n hn k =>
    hNf k n (le_trans (Finset.le_sup (f := Nf) (Finset.mem_univ k)) hn)⟩

/- **Sufficiency.** A self-cooperative reactive strategy with
`∑ k, c k (1 - e_k a) ≤ ∑ k, b k (1 - p k a)` for every profile `a` is a Nash equilibrium. -/
theorem isNash_of_condition {b c : Fin m → ℝ} (hc : ∀ k, 0 < c k) (hcb : ∀ k, c k < b k)
    (hsc : IsSelfCooperative (reactive p p₀ hp hp₀))
    (hcond : ∀ a : Fin m → Bool, ∑ k, c k * (1 - (if a k then 1 else 0)) ≤
      ∑ k, b k * (1 - p k a)) :
    IsNash b c (reactive p p₀ hp hp₀) := by
  intro τ η hη
  have hb : ∀ k, 0 ≤ b k := fun k => (hc k).le.trans (hcb k).le
  set S := ∑ k, (b k - c k) with hS
  set B := ∑ k, b k with hB
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by linarith [hcb k]
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => hb k
  obtain ⟨ε₁, hε₁, hu⟩ := hsc.uniform (η := η / (3 * (S + 1))) (by positivity)
  refine ⟨min ε₁ (η / (3 * (B + 1))), lt_min hε₁ (by positivity), fun ε h0 h1 => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))
  refine ⟨max N₁ (⌈3 * (B + 1) / η⌉₊ + 1), fun n hn n' hn' => ?_⟩
  have hεB : (ε : ℝ) * B ≤ η / 3 := by
    have h2 : (ε : ℝ) < η / (3 * (B + 1)) := lt_of_lt_of_le h1 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [ε.2.1]
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hBn : B / n ≤ η / 3 := by
    have h1 : 3 * (B + 1) / η < n := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right N₁ _) hn)
    rw [div_lt_iff₀ hη] at h1
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hM : ∀ a : Fin m → Bool, ∑ k, (b k * perturb ε (p k a) - c k * (if a k then 1 else 0)) ≤
      S + ε * B := by
    intro a
    have h := hcond a
    have e : ∑ k, (b k * perturb ε (p k a) - c k * (if a k then 1 else 0)) ≤
        ∑ k, (b k * (p k a + ε) - c k * (if a k then 1 else 0)) :=
      Finset.sum_le_sum fun k _ => by
        nlinarith [perturb_le_add ε.2.1 (hp k a), hb k]
    have e2 : ∑ k, (b k * (p k a + ε) - c k * (if a k then 1 else 0)) =
        S + ε * B + (∑ k, c k * (1 - (if a k then 1 else 0)) - ∑ k, b k * (1 - p k a)) := by
      simp only [hS, hB, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hdev : avgPayoffTwo b c (withErrors ε (reactive p p₀ hp hp₀)) (withErrors ε τ) n ≤
      S + ε * B + B / n := by
    rw [withErrors_reactive]
    have hsum := sum_payoffTwo_reactive_le (p := fun k a => perturb ε (p k a))
      (p₀ := fun k => perturb ε (p₀ k)) (hp := fun k a => perturb_mem ε.2 (hp k a))
      (hp₀ := fun k => perturb_mem ε.2 (hp₀ k)) hb (withErrors ε τ) hM n
    unfold avgPayoffTwo
    rw [inv_mul_le_iff₀ hnpos]
    have e : (n : ℝ) * (S + ε * B + B / n) = n * (S + ε * B) + B := by
      field_simp
    rw [e]
    exact hsum
  have hself : S - η / 3 ≤ avgPayoffTwo b c (withErrors ε (reactive p p₀ hp hp₀))
      (withErrors ε (reactive p p₀ hp hp₀)) n' := by
    rw [avgPayoffTwo_self]
    have h := hN₁ n' (le_trans (le_max_left _ _) hn')
    have hle : S - S * (η / (3 * (S + 1))) ≤ ∑ k, (b k - c k) *
        avgCoopOne (withErrors ε (reactive p p₀ hp hp₀)) (withErrors ε (reactive p p₀ hp hp₀))
          k n' := by
      have : S - S * (η / (3 * (S + 1))) = ∑ k, (b k - c k) * (1 - η / (3 * (S + 1))) := by
        rw [← Finset.sum_mul, ← hS]
        ring
      rw [this]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (by linarith [hcb k])
    have h3 : S * (η / (3 * (S + 1))) ≤ η / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  linarith

end Partner

end Domains.Biology.Ecology.MultichannelPartnerStrategies
