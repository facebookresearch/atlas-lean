/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PublicLotteryOneShot
import Mathlib.Tactic

/-! Tests for `MathlibExt.GameTheory.PublicLotteryRepeatedGame` and
`MathlibExt.GameTheory.PublicLotteryOneShot`.

* A two-player game with a biased public coin (`true` with probability `1/3`). Player `0`
  plays the current draw, player `1` repeats player `0`'s previous action, and player `0` earns
  `1` when the two actions match. The values are computed, not assumed:
  - the one- and two-period horizon values by unfolding the definitions;
  - the per-period expectations `1/3, 5/9, 5/9, …` and the truncated discounted sums;
  - the infinite-horizon value twice: from the discounted series of period expectations and from
    the one-shot equality theorem, with the same result `(1 - δ)/3 + 5δ/9` at the empty history;
  - before versus after the draw: at `δ = 1/2` the value is `4/9` before the draw, `13/18` after
    `true` and `11/36` after `false`, and the pre-draw value is the coin-weighted average.
* The one-shot upper bound: no profile gives player `0` more than the largest stage payoff `1`.
* Independent mixed actions with positive probabilities `1/4` and `2/3`: the matching player's
  value is `5/12` before and after every draw.
* The one-shot verification of subgame perfection: in a game where `true` is dominant for each
  player, always playing `true` is subgame perfect, with value `1`.
* A negative: `selfPunish` plays `true` on the path and is optimal for player `0` at the root,
  but after the off-path history `offPath` (one draw in which player `0` played `false`) it
  keeps player `0` at `false`. The complete deviation `alwaysTrue` then gives `1 > 0`, so
  `selfPunish` is not subgame perfect.
-/

namespace MathlibExtTest.GameTheory.PublicLotteryRepeatedGame

open MathlibExt.GameTheory MathlibExt.GameTheory.PublicLotteryRepeatedGame Convexity Finset
  Filter Topology

/-- The coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ Bool :=
  StdSimplex.duple true false hp0 (sub_nonneg.mpr hp1) (by ring)

theorem coin_weights (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (coin p hp0 hp1).weights b = if b then p else 1 - p := by
  cases b <;> simp [coin, StdSimplex.duple]

/-- The biased public coin: `true` with probability `1/3`. -/
noncomputable def L : StdSimplex ℝ Bool := coin (1 / 3) (by norm_num) (by norm_num)

theorem L_true : L.weights true = 1 / 3 := by simp [L, coin_weights]

theorem L_false : L.weights false = 2 / 3 := by simp [L, coin_weights]; norm_num

/-- Histories and profiles of the two-player game with Boolean actions and a Boolean coin. -/
abbrev H := History (fun _ : Fin 2 => Bool) Bool

/-- When every player plays a point mass, the expectation over action profiles evaluates at the
pure profile. -/
theorem sum_actionProb_single (ρ : Profile (fun _ : Fin 2 => Bool) Bool) (h : H) (ω : Bool)
    (s : ∀ _ : Fin 2, Bool) (hs : ∀ j, ρ j h ω = StdSimplex.single (s j))
    (f : (∀ _ : Fin 2, Bool) → ℝ) : ∑ a, actionProb ρ h ω a * f a = f s := by
  rw [Finset.sum_eq_single s]
  · simp [actionProb, hs]
  · intro a _ has
    obtain ⟨j, hj⟩ := Function.ne_iff.mp has
    rw [actionProb, Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    rw [hs j, StdSimplex.weights_single, Finsupp.single_eq_of_ne hj]
  · simp

theorem sum_profile_bool (f : (∀ _ : Fin 2, Bool) → ℝ) :
    ∑ a, f a = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  have he : ∀ x y : Bool, (piFinTwoEquiv fun _ => Bool).symm (x, y) = ![x, y] := by
    intro x y; ext j; fin_cases j <;> rfl
  simp only [Fintype.sum_bool, he]
  ring

section HistoryDependent

/-- Player `0` earns `1` when the two actions match; player `1` earns `1` for `true`. -/
def G : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i a => if i = 0 then (if a 0 = a 1 then 1 else 0) else (if a 1 then 1 else 0)
  strategy_nonempty := fun _ => inferInstance

/-- Player `0`'s action in the previous period, `true` before the first period. -/
def last (h : H) : Bool :=
  match h with
  | [] => true
  | p :: _ => p.2 0

/-- Player `0` plays the current draw; player `1` repeats player `0`'s previous action. -/
noncomputable def ρ : Profile (fun _ : Fin 2 => Bool) Bool :=
  fun j h ω => if j = 0 then StdSimplex.single ω else StdSimplex.single (last h)

theorem ρ_single (h : H) (ω : Bool) (j : Fin 2) :
    ρ j h ω = StdSimplex.single (![ω, last h] j) := by
  fin_cases j <;> simp [ρ]

theorem sum_actionProb_ρ (h : H) (ω : Bool) (f : (∀ _ : Fin 2, Bool) → ℝ) :
    ∑ a, actionProb ρ h ω a * f a = f ![ω, last h] :=
  sum_actionProb_single ρ h ω _ (ρ_single h ω) f

theorem payoff_zero (ω b : Bool) : G.payoff 0 ![ω, b] = if ω = b then 1 else 0 := by
  simp [G]

/-- The chance that the draw matches `b`. -/
noncomputable def matchProb (b : Bool) : ℝ := if b then 1 / 3 else 2 / 3

theorem sum_L_match (b : Bool) :
    ∑ ω, L.weights ω * (if ω = b then (1 : ℝ) else 0) = matchProb b := by
  cases b <;> simp [L_true, L_false, matchProb]

theorem sum_L_matchProb : ∑ ω, L.weights ω * matchProb ω = 5 / 9 := by
  simp [L_true, L_false, matchProb]; norm_num

/-! #### Bounded horizons, computed by unfolding the definitions -/

theorem horizonValue_one (δ : ℝ) (h : H) :
    horizonValue G L δ ρ 0 1 h = (1 - δ) * matchProb (last h) := by
  simp only [horizonValue_succ, horizonValueAfter, horizonValue_zero, sum_actionProb_ρ,
    payoff_zero, mul_zero, add_zero]
  rw [← sum_L_match, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem horizonValue_two (δ : ℝ) :
    horizonValue G L δ ρ 0 2 [] = (1 - δ) * (1 / 3 + δ * (5 / 9)) := by
  simp only [horizonValue_succ (T := 1), horizonValueAfter, horizonValue_one, sum_actionProb_ρ,
    payoff_zero]
  simp only [last]
  simp [L_true, L_false, matchProb]
  ring

/-! #### Period expectations and the discounted series -/

theorem periodExpectation_zero (h : H) :
    periodExpectation G L ρ 0 0 h = matchProb (last h) := by
  simp only [periodExpectation, sum_actionProb_ρ, payoff_zero]
  exact sum_L_match _

theorem periodExpectation_succ_eq (t : ℕ) (h : H) : periodExpectation G L ρ 0 (t + 1) h =
    ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a * periodExpectation G L ρ 0 t ((ω, a) :: h) :=
  rfl

theorem periodExpectation_succ (t : ℕ) (h : H) : periodExpectation G L ρ 0 (t + 1) h = 5 / 9 := by
  induction t generalizing h with
  | zero =>
    simp only [periodExpectation_succ_eq, sum_actionProb_ρ]
    have : ∀ ω : Bool, periodExpectation G L ρ 0 0 ((ω, ![ω, last h]) :: h) = matchProb ω :=
      fun ω => periodExpectation_zero _
    simp only [this]
    exact sum_L_matchProb
  | succ t ih =>
    simp only [periodExpectation_succ_eq (t + 1), sum_actionProb_ρ]
    have : ∀ ω : Bool, periodExpectation G L ρ 0 (t + 1) ((ω, ![ω, last h]) :: h) = 5 / 9 :=
      fun ω => ih _
    simp only [this, ← Finset.sum_mul, L.total_of_fintype, one_mul]

/-- The bounded-horizon value agrees with the normalized truncated discounted sum of the period
expectations `1/3, 5/9`. -/
theorem horizonValue_two_eq_truncated (δ : ℝ) :
    horizonValue G L δ ρ 0 2 [] = (1 - δ) *
      MathlibExt.DiscountedSum.truncatedValue δ (fun t => periodExpectation G L ρ 0 t []) 2 ∧
    MathlibExt.DiscountedSum.truncatedValue δ (fun t => periodExpectation G L ρ 0 t []) 2 =
      1 / 3 + δ * (5 / 9) := by
  refine ⟨horizonValue_eq_truncatedValue G L δ ρ 0 2 [], ?_⟩
  simp [MathlibExt.DiscountedSum.truncatedValue, Finset.sum_range_succ, periodExpectation_zero,
    periodExpectation_succ, last, matchProb]

/-- **The infinite-horizon value from the discounted series** of period expectations. -/
theorem value_nil_of_series {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    value G L δ ρ 0 [] = (1 - δ) * (1 / 3) + δ * (5 / 9) := by
  rw [value_eq_discountedValue G L hδ0 hδ1, MathlibExt.DiscountedSum.discountedValue]
  have hgeo : HasSum (fun t : ℕ => δ ^ t) (1 - δ)⁻¹ := hasSum_geometric_of_lt_one hδ0 hδ1
  have hs : HasSum (fun t : ℕ => δ ^ (t + 1) * periodExpectation G L ρ 0 (t + 1) [])
      (δ * (5 / 9) * (1 - δ)⁻¹) := by
    have := hgeo.mul_left (δ * (5 / 9))
    convert this using 1
    funext t
    rw [periodExpectation_succ, pow_succ]
    ring
  rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hs.summable), hs.tsum_eq,
    pow_zero, one_mul, periodExpectation_zero]
  simp only [last, matchProb, ↓reduceIte]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp

/-! #### The same value from the one-shot equality theorem -/

/-- Candidate value before the draw. -/
noncomputable def v (δ : ℝ) (h : H) : ℝ := (1 - δ) * matchProb (last h) + δ * (5 / 9)

/-- Candidate value after the draw `ω`. -/
noncomputable def q (δ : ℝ) (h : H) (ω : Bool) : ℝ :=
  (1 - δ) * (if ω = last h then 1 else 0) + δ * ((1 - δ) * matchProb ω + δ * (5 / 9))

theorem sum_q (δ : ℝ) (h : H) : ∑ ω, L.weights ω * q δ h ω = v δ h := by
  have h1 := sum_L_match (last h)
  have h2 := sum_L_matchProb
  have hL := L.total_of_fintype
  simp only [Fintype.sum_bool] at h1 h2 hL ⊢
  simp only [q, v]
  linear_combination (1 - δ) * h1 + δ * (1 - δ) * h2 + δ * δ * (5 / 9) * hL

theorem abs_v_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : H) : |v δ h| ≤ 1 := by
  have hm : 0 ≤ matchProb (last h) ∧ matchProb (last h) ≤ 1 := by
    unfold matchProb; split_ifs <;> norm_num
  rw [abs_le]; constructor <;> simp only [v] <;> nlinarith

theorem oneShotValue_ρ (δ : ℝ) (h : H) (ω : Bool) :
    oneShotValue G δ ρ 0 (v δ) h ω = q δ h ω := by
  simp only [oneShotValue, sum_actionProb_ρ, payoff_zero, v, q]
  rfl

theorem value_eq_v {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ h, value G L δ ρ 0 h = v δ h) ∧ ∀ h ω, valueAfter G L δ ρ 0 h ω = q δ h ω :=
  value_eq_and_valueAfter_eq_of_oneShotValue_eq G L hδ0 hδ1 ρ 0 (v δ) (q δ) (sum_q δ)
    (abs_v_le hδ0 hδ1) (oneShotValue_ρ δ)

/-- The series and the one-shot theorem give the same value at the empty history. -/
theorem value_nil_agree {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    value G L δ ρ 0 [] = v δ [] := by
  rw [value_nil_of_series hδ0 hδ1, v]
  simp [last, matchProb]

/-! #### Before versus after the draw -/

/-- At `δ = 1/2` the value is `4/9` before the draw, `13/18` after `true` and `11/36` after
`false`; the pre-draw value is the coin-weighted average of the post-draw values. -/
theorem timing_half :
    value G L (1 / 2) ρ 0 [] = 4 / 9 ∧ valueAfter G L (1 / 2) ρ 0 [] true = 13 / 18 ∧
      valueAfter G L (1 / 2) ρ 0 [] false = 11 / 36 ∧
      value G L (1 / 2) ρ 0 [] = L.weights true * valueAfter G L (1 / 2) ρ 0 [] true +
        L.weights false * valueAfter G L (1 / 2) ρ 0 [] false := by
  have hv := value_eq_v (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv.1]; simp [v, last, matchProb]; norm_num
  · rw [hv.2]; simp [q, last, matchProb]; norm_num
  · rw [hv.2]; simp [q, last, matchProb]; norm_num
  · rw [value_eq_sum G L (by norm_num) (by norm_num), Fintype.sum_bool]

/-- After a history in which player `0` last played `false`, the value before the draw differs
from the value at the empty history. -/
theorem value_after_false_history :
    value G L (1 / 2) ρ 0 [(false, ![false, true])] = 11 / 18 := by
  rw [(value_eq_v (δ := 1 / 2) (by norm_num) (by norm_num)).1]
  simp [v, last, matchProb]; norm_num

/-! #### Independent mixed actions -/

/-- Player `0` plays `true` with probability `1/4` and player `1` with probability `2/3`, at
every history and draw, independently. -/
noncomputable def mixed : Profile (fun _ : Fin 2 => Bool) Bool :=
  fun j _ _ => if j = 0 then coin (1 / 4) (by norm_num) (by norm_num)
    else coin (2 / 3) (by norm_num) (by norm_num)

/-- Under the independent mixed actions the four action profiles have probabilities
`1/4 · 2/3`, `1/4 · 1/3`, `3/4 · 2/3`, `3/4 · 1/3`, all positive. -/
theorem actionProb_mixed (h : H) (ω : Bool) :
    actionProb mixed h ω ![true, true] = 1 / 6 ∧ actionProb mixed h ω ![true, false] = 1 / 12 ∧
      actionProb mixed h ω ![false, true] = 1 / 2 ∧
      actionProb mixed h ω ![false, false] = 1 / 4 := by
  simp [actionProb, Fin.prod_univ_two, mixed, coin_weights]
  norm_num

/-- The expected normalized payoff of the matching player under independent mixing is
`P(match) = 1/4 · 2/3 + 3/4 · 1/3 = 5/12`, before and after every draw. -/
theorem value_mixed {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ h, value G L δ mixed 0 h = 5 / 12) ∧ ∀ h ω, valueAfter G L δ mixed 0 h ω = 5 / 12 := by
  refine value_eq_and_valueAfter_eq_of_oneShotValue_eq G L (B := 1) hδ0 hδ1 mixed 0
    (fun _ => 5 / 12) (fun _ _ => 5 / 12) (fun _ => sum_mul_const L.total_of_fintype _)
    (fun _ => by norm_num) fun h ω => ?_
  obtain ⟨h1, h2, h3, h4⟩ := actionProb_mixed h ω
  rw [oneShotValue, sum_profile_bool, h1, h2, h3, h4]
  simp [G]
  ring

/-! #### The one-shot upper bound for arbitrary profiles -/

/-- Whatever the profile, player `0`'s expected normalized payoff after any history and draw is
at most the largest stage payoff `1`. -/
theorem valueAfter_le_one (ρ' : Profile (fun _ : Fin 2 => Bool) Bool) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h : H) (ω : Bool) : valueAfter G L δ ρ' 0 h ω ≤ 1 := by
  refine valueAfter_le_of_oneShotValue_le G L (B := 1) hδ0 hδ1 ρ' 0 (fun _ => 1) (fun _ _ => 1)
    (fun _ => (sum_mul_const L.total_of_fintype 1).le) (fun _ => by norm_num)
    (fun h ω => ?_) h ω
  refine sum_mul_le_of_le (actionProb_nonneg ρ' h ω) (sum_actionProb ρ' h ω) fun a => ?_
  have : G.payoff 0 a ≤ 1 := by simp only [G]; split_ifs <;> norm_num
  nlinarith

end HistoryDependent

section Dominant

/-- Each player earns `1` for playing `true`, whatever the other does. -/
def D : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i a => if a i then 1 else 0
  strategy_nonempty := fun _ => inferInstance

/-- Always play `true`. -/
noncomputable def allTrue : Profile (fun _ : Fin 2 => Bool) Bool :=
  fun _ _ _ => StdSimplex.single true

/-- **One-shot verification.** Always playing the dominant action is subgame perfect, and its
expected normalized payoff is `1` after every history. -/
theorem allTrue_isSubgamePerfect {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect D L δ allTrue ∧ ∀ i h, value D L δ allTrue i h = 1 := by
  refine isSubgamePerfect_of_oneShot D L hδ0 hδ1 allTrue (fun _ _ => 1) (fun _ _ _ => 1)
    (fun _ => 1) (fun _ _ => sum_mul_const L.total_of_fintype 1)
    (fun _ _ => by norm_num) (fun i h ω => ?_) (fun i τ h ω => ?_)
  · rw [oneShotValue, sum_actionProb_single allTrue h ω (fun _ => true) (fun _ => rfl)]
    simp [D]
  · refine sum_mul_le_of_le (actionProb_nonneg _ h ω) (sum_actionProb _ h ω) fun a => ?_
    have : D.payoff i a ≤ 1 := by simp only [D]; split_ifs <;> norm_num
    nlinarith

/-! #### A profile that fails only off the equilibrium path -/

/-- Whether player `0` played `false` in the previous period. -/
def punished (h : H) : Bool :=
  match h with
  | [] => false
  | p :: _ => !(p.2 0)

/-- Both players play `true`, except right after player `0` played `false`, when both play
`false`. On the path only `true` is played; once player `0` plays `false`, the profile keeps
both players at `false` forever. -/
noncomputable def selfPunish : Profile (fun _ : Fin 2 => Bool) Bool :=
  fun _ h _ => if punished h then StdSimplex.single false else StdSimplex.single true

theorem punished_cons (ω : Bool) (a : ∀ _ : Fin 2, Bool) (h : H) :
    punished ((ω, a) :: h) = !(a 0) := rfl

/-- Value of `selfPunish` for player `0`: `0` after a punished history, `1` otherwise. -/
noncomputable def vPunish (h : H) : ℝ := if punished h then 0 else 1

theorem value_selfPunish {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ h, value D L δ selfPunish 0 h = vPunish h) ∧
      ∀ h ω, valueAfter D L δ selfPunish 0 h ω = vPunish h := by
  refine value_eq_and_valueAfter_eq_of_oneShotValue_eq D L (B := 1) hδ0 hδ1 selfPunish 0
    vPunish (fun h _ => vPunish h) (fun h => sum_mul_const L.total_of_fintype _)
    (fun h => by unfold vPunish; split_ifs <;> norm_num) fun h ω => ?_
  rw [oneShotValue, sum_actionProb_single selfPunish h ω (fun _ => !(punished h))
    (fun j => by cases hp : punished h <;> simp [selfPunish, hp])]
  cases hp : punished h <;> simp [D, vPunish, punished_cons, hp]

/-- Deviation of player `0`: always play `true`. -/
noncomputable def alwaysTrue : History (fun _ : Fin 2 => Bool) Bool → Bool → StdSimplex ℝ Bool :=
  fun _ _ => StdSimplex.single true

/-- Against `selfPunish`, the deviation `alwaysTrue` gives player `0` the value `1` after every
history and draw. -/
theorem valueAfter_alwaysTrue {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : H) (ω : Bool) :
    valueAfter D L δ (Function.update selfPunish 0 alwaysTrue) 0 h ω = 1 := by
  refine (value_eq_and_valueAfter_eq_of_oneShotValue_eq D L (B := 1) hδ0 hδ1 _ 0
    (fun _ => 1) (fun _ _ => 1) (fun _ => sum_mul_const L.total_of_fintype _)
    (fun _ => by norm_num) fun h ω => ?_).2 h ω
  rw [oneShotValue, sum_actionProb_single _ h ω ![true, !(punished h)] fun j => ?_]
  · simp [D]
  · fin_cases j
    · simp [alwaysTrue]
    · cases hp : punished h <;> simp [selfPunish, hp]

/-- The off-path history after one draw: heads came up and player `0` played `false`. -/
def offPath : H := [(true, ![false, true])]

/-- **At the root `selfPunish` is optimal for player `0`:** no behavior strategy, after either
draw, beats its value `1`. -/
theorem selfPunish_root_optimal {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (τ : History (fun _ : Fin 2 => Bool) Bool → Bool → StdSimplex ℝ Bool) (ω : Bool) :
    valueAfter D L δ (Function.update selfPunish 0 τ) 0 [] ω ≤
      valueAfter D L δ selfPunish 0 [] ω := by
  rw [(value_selfPunish hδ0 hδ1).2]
  simp only [vPunish, punished, Bool.false_eq_true, ↓reduceIte]
  refine valueAfter_le_of_oneShotValue_le D L (B := 1) hδ0 hδ1 _ 0 (fun _ => 1) (fun _ _ => 1)
    (fun _ => (sum_mul_const L.total_of_fintype 1).le) (fun _ => by norm_num)
    (fun h ω => ?_) [] ω
  refine sum_mul_le_of_le (actionProb_nonneg _ h ω) (sum_actionProb _ h ω) fun a => ?_
  have : D.payoff 0 a ≤ 1 := by simp only [D]; split_ifs <;> norm_num
  nlinarith

/-- **A strictly profitable deviation off the path.** At the history `offPath`, after either
draw, `selfPunish` gives player `0` the value `0` and the complete strategy `alwaysTrue` gives
`1`. -/
theorem selfPunish_offPath_deviation {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ω : Bool) :
    valueAfter D L δ selfPunish 0 offPath ω = 0 ∧
      valueAfter D L δ (Function.update selfPunish 0 alwaysTrue) 0 offPath ω = 1 ∧
      valueAfter D L δ selfPunish 0 offPath ω <
        valueAfter D L δ (Function.update selfPunish 0 alwaysTrue) 0 offPath ω := by
  have h0 : valueAfter D L δ selfPunish 0 offPath ω = 0 := by
    rw [(value_selfPunish hδ0 hδ1).2]; simp [vPunish, punished, offPath]
  have h1 := valueAfter_alwaysTrue hδ0 hδ1 offPath ω
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

/-- **The equilibrium predicate rejects `selfPunish`,** although it is optimal at the root:
subgame perfection is checked at the off-path history `offPath`. -/
theorem selfPunish_not_isSubgamePerfect {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsSubgamePerfect D L δ selfPunish := by
  intro hspe
  have hle := hspe 0 alwaysTrue offPath true
  have hlt := (selfPunish_offPath_deviation hδ0 hδ1 true).2.2
  exact absurd hle (not_le.mpr hlt)

end Dominant

end MathlibExtTest.GameTheory.PublicLotteryRepeatedGame
