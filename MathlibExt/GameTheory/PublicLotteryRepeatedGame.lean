/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.GameTheory.MixedNashExistence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum

/-!
# Infinitely repeated games with a public lottery

A finite stage game `G : StrategicGame ι A` is played in periods `0, 1, 2, …`. At the start of
every period a public lottery draws an outcome `ω : Ω` with law `L : StdSimplex ℝ Ω`, independently
of everything before, and every player observes it. Then the players act simultaneously: player
`i` draws an action from the mixed action that their behavior strategy prescribes at the public
history and the current outcome, independently of the other players and of the past. After the
period the lottery outcome and the realized action profile become public.

* A public `History` lists the past periods, most recent first; each entry is the lottery outcome
  and the realized action profile.
* A `Profile` gives every player a behavior strategy: a mixed action for every history and every
  current lottery outcome. Pure strategies are the profiles whose mixed actions are point masses.
* `horizonValue G L δ ρ i T h` is player `i`'s expected normalized discounted payoff,
  `(1 - δ) * ∑_{t < T} δ ^ t * u_i(a_t)`, over the next `T` periods from the history `h`, before
  the lottery of the current period is drawn. It is computed exactly from the finite laws of the
  next `T` periods by conditioning on the first one. `horizonValueAfter` is the same quantity
  once the current outcome `ω` has been observed.
* `value` and `valueAfter` are the limits of these finite-horizon expectations as `T → ∞`.
  `tendsto_horizonValue` and `tendsto_horizonValueAfter` prove that these limits exist for every
  profile when `0 ≤ δ < 1`. They are not assumed.
* `IsSubgamePerfect G L δ ρ` says that at every history and every lottery outcome, including
  histories that `ρ` never reaches and outcomes of probability zero, no player gains by switching
  to any other behavior strategy of the whole game. `IsSubgamePerfect.value_update_le` gives the
  same at every history before the lottery is drawn.

## Main results

* `abs_horizonValue_succ_sub_le`: successive horizon values differ by at most
  `(1 - δ) * M * δ ^ T` when every stage payoff of the player is at most `M` in absolute value.
* `tendsto_horizonValue`, `tendsto_horizonValueAfter`: the expected normalized payoff exists.
* `value_eq_sum`, `valueAfter_eq_sum`: the Bellman decompositions of the limit values.
* `horizonValue_eq_truncatedValue`, `value_eq_discountedValue`: the values are the normalized
  discounted sums `(1 - δ) * ∑ δ ^ t * E[u_i(a_t)]` of the period-by-period expectations.
* `value_congr`: values after a history depend only on the continuation strategies.

## References

* R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press, 1992, §2.3.B
  (infinitely repeated games, normalized present value, public randomization).
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §8.3
  (discounting criterion and the normalized payoff `(1 - δ) ∑ δ^t u_t`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.PublicLotteryRepeatedGame

open Convexity Finset Filter Topology MathlibExt.GameTheory.MixedNashExistence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {Ω : Type*} [Fintype Ω]

/-- A public history: the past periods, most recent first. Each entry is that period's public
lottery outcome and realized action profile. -/
abbrev History (A : ι → Type*) (Ω : Type*) := List (Ω × (∀ i, A i))

/-- A behavior-strategy profile: player `i` chooses a mixed action of the stage game at every
public history and every current lottery outcome. -/
abbrev Profile (A : ι → Type*) (Ω : Type*) := ∀ i, History A Ω → Ω → StdSimplex ℝ (A i)

/-- The probability that the players' independent draws produce the action profile `a` at
history `h` after the lottery outcome `ω`. -/
def actionProb (ρ : Profile A Ω) (h : History A Ω) (ω : Ω) (a : ∀ i, A i) : ℝ :=
  ∏ j, (ρ j h ω).weights (a j)

/-- Player `i`'s expected normalized discounted payoff over the next `T` periods from the public
history `h`, before the current lottery is drawn. -/
noncomputable def horizonValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    (ρ : Profile A Ω) (i : ι) : ℕ → History A Ω → ℝ
  | 0, _ => 0
  | T + 1, h => ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a *
      ((1 - δ) * G.payoff i a + δ * horizonValue G L δ ρ i T ((ω, a) :: h))

/-- Player `i`'s expected normalized discounted payoff over the next `T + 1` periods from the
history `h` once the current lottery outcome `ω` has been observed. -/
noncomputable def horizonValueAfter (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    (ρ : Profile A Ω) (i : ι) (T : ℕ) (h : History A Ω) (ω : Ω) : ℝ :=
  ∑ a, actionProb ρ h ω a * ((1 - δ) * G.payoff i a + δ * horizonValue G L δ ρ i T ((ω, a) :: h))

/-- Player `i`'s expected normalized discounted payoff of the infinite game from the history `h`,
before the current lottery is drawn: the limit of the finite-horizon expectations. -/
noncomputable def value (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ) (ρ : Profile A Ω)
    (i : ι) (h : History A Ω) : ℝ :=
  limUnder atTop fun T => horizonValue G L δ ρ i T h

/-- Player `i`'s expected normalized discounted payoff of the infinite game from the history `h`
after the current lottery outcome `ω` has been observed. -/
noncomputable def valueAfter (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    (ρ : Profile A Ω) (i : ι) (h : History A Ω) (ω : Ω) : ℝ :=
  limUnder atTop fun T => horizonValueAfter G L δ ρ i T h ω

/-- Subgame perfection: at every public history and every current lottery outcome, no player
gains by replacing their behavior strategy with any other behavior strategy of the whole game. -/
def IsSubgamePerfect (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ) (ρ : Profile A Ω) :
    Prop :=
  ∀ (i : ι) (τ : History A Ω → Ω → StdSimplex ℝ (A i)) (h : History A Ω) (ω : Ω),
    valueAfter G L δ (Function.update ρ i τ) i h ω ≤ valueAfter G L δ ρ i h ω

theorem horizonValue_zero (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ) (ρ : Profile A Ω)
    (i : ι) (h : History A Ω) : horizonValue G L δ ρ i 0 h = 0 := rfl

theorem horizonValue_succ (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ) (ρ : Profile A Ω)
    (i : ι) (T : ℕ) (h : History A Ω) :
    horizonValue G L δ ρ i (T + 1) h = ∑ ω, L.weights ω * horizonValueAfter G L δ ρ i T h ω := rfl

/-! ### Weighted averages -/

section Average

variable {X : Type*} [Fintype X]

/-- A weighted average with nonnegative weights summing to `1` is at most any upper bound. -/
theorem sum_mul_le_of_le {p g : X → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hg : ∀ x, g x ≤ c) : ∑ x, p x * g x ≤ c := by
  calc ∑ x, p x * g x ≤ ∑ x, p x * c :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hp x)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

/-- A weighted average with nonnegative weights summing to `1` is at least any lower bound. -/
theorem le_sum_mul_of_le {p g : X → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hg : ∀ x, c ≤ g x) : c ≤ ∑ x, p x * g x := by
  calc c = ∑ x, p x * c := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ x, p x * g x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hp x)

theorem abs_sum_mul_le {p g : X → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hg : ∀ x, |g x| ≤ c) : |∑ x, p x * g x| ≤ c := by
  rw [abs_le]
  exact ⟨le_sum_mul_of_le hp hp1 fun x => (abs_le.mp (hg x)).1,
    sum_mul_le_of_le hp hp1 fun x => (abs_le.mp (hg x)).2⟩

theorem sum_mul_const {p : X → ℝ} (hp1 : ∑ x, p x = 1) (c : ℝ) : ∑ x, p x * c = c := by
  rw [← Finset.sum_mul, hp1, one_mul]

end Average

omit [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype Ω] in
theorem actionProb_nonneg (ρ : Profile A Ω) (h : History A Ω) (ω : Ω) (a : ∀ i, A i) :
    0 ≤ actionProb ρ h ω a :=
  Finset.prod_nonneg fun j _ => (ρ j h ω).weights_nonneg (a j)

omit [Fintype Ω] in
/-- The players' independent draws give a probability law on action profiles. -/
theorem sum_actionProb (ρ : Profile A Ω) (h : History A Ω) (ω : Ω) :
    ∑ a, actionProb ρ h ω a = 1 := by
  unfold actionProb
  rw [← Fintype.prod_sum (fun j b => (ρ j h ω).weights b)]
  exact Finset.prod_eq_one fun j _ => (ρ j h ω).total_of_fintype

/-! ### Existence of the expected normalized payoff -/

theorem abs_horizonValue_succ_sub_le (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ M : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ρ : Profile A Ω) (i : ι) (hM : ∀ a, |G.payoff i a| ≤ M)
    (T : ℕ) (h : History A Ω) :
    |horizonValue G L δ ρ i (T + 1) h - horizonValue G L δ ρ i T h| ≤ (1 - δ) * M * δ ^ T := by
  induction T generalizing h with
  | zero =>
    simp only [horizonValue_succ, horizonValueAfter, horizonValue_zero, mul_zero, add_zero,
      sub_zero, pow_zero, mul_one]
    refine abs_sum_mul_le (fun ω => L.weights_nonneg ω) L.total_of_fintype fun ω => ?_
    refine abs_sum_mul_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) fun a => ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1)]
    exact mul_le_mul_of_nonneg_left (hM a) (sub_nonneg.mpr hδ1)
  | succ T ih =>
    have key : horizonValue G L δ ρ i (T + 1 + 1) h - horizonValue G L δ ρ i (T + 1) h =
        ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a *
          (δ * (horizonValue G L δ ρ i (T + 1) ((ω, a) :: h) -
            horizonValue G L δ ρ i T ((ω, a) :: h))) := by
      simp only [horizonValue_succ (T := T + 1), horizonValue_succ (T := T), horizonValueAfter,
        ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [key]
    refine abs_sum_mul_le (fun ω => L.weights_nonneg ω) L.total_of_fintype fun ω => ?_
    refine abs_sum_mul_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) fun a => ?_
    rw [abs_mul, abs_of_nonneg hδ0, pow_succ]
    calc δ * |horizonValue G L δ ρ i (T + 1) ((ω, a) :: h) -
          horizonValue G L δ ρ i T ((ω, a) :: h)| ≤ δ * ((1 - δ) * M * δ ^ T) :=
          mul_le_mul_of_nonneg_left (ih _) hδ0
      _ = (1 - δ) * M * (δ ^ T * δ) := by ring

theorem cauchySeq_horizonValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) :
    CauchySeq fun T => horizonValue G L δ ρ i T h := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, |G.payoff i a| ≤ M :=
    ⟨∑ a, |G.payoff i a|, fun a =>
      Finset.single_le_sum (f := fun a => |G.payoff i a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)⟩
  refine cauchySeq_of_le_geometric δ ((1 - δ) * M) hδ1 fun T => ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_horizonValue_succ_sub_le G L hδ0 hδ1.le ρ i hM T h

/-- **The expected normalized payoff exists.** For `0 ≤ δ < 1`, the finite-horizon expected
normalized payoffs converge, for every profile and every history. -/
theorem tendsto_horizonValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) :
    Tendsto (fun T => horizonValue G L δ ρ i T h) atTop (𝓝 (value G L δ ρ i h)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_horizonValue G L hδ0 hδ1 ρ i h))

theorem tendsto_horizonValueAfter_sum (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) (ω : Ω) :
    Tendsto (fun T => horizonValueAfter G L δ ρ i T h ω) atTop
      (𝓝 (∑ a, actionProb ρ h ω a *
        ((1 - δ) * G.payoff i a + δ * value G L δ ρ i ((ω, a) :: h)))) := by
  unfold horizonValueAfter
  refine tendsto_finsetSum _ fun a _ => ?_
  exact ((tendsto_horizonValue G L hδ0 hδ1 ρ i _).const_mul δ |>.const_add _).const_mul _

/-- The expected normalized payoff after the lottery outcome exists. -/
theorem tendsto_horizonValueAfter (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) (ω : Ω) :
    Tendsto (fun T => horizonValueAfter G L δ ρ i T h ω) atTop
      (𝓝 (valueAfter G L δ ρ i h ω)) :=
  tendsto_nhds_limUnder ⟨_, tendsto_horizonValueAfter_sum G L hδ0 hδ1 ρ i h ω⟩

/-- **Bellman decomposition after the lottery.** The value after outcome `ω` is today's expected
normalized stage payoff plus `δ` times the expected value of the next history. -/
theorem valueAfter_eq_sum (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) (ω : Ω) :
    valueAfter G L δ ρ i h ω = ∑ a, actionProb ρ h ω a *
      ((1 - δ) * G.payoff i a + δ * value G L δ ρ i ((ω, a) :: h)) :=
  tendsto_nhds_unique (tendsto_horizonValueAfter G L hδ0 hδ1 ρ i h ω)
    (tendsto_horizonValueAfter_sum G L hδ0 hδ1 ρ i h ω)

/-- **Bellman decomposition before the lottery.** The value before the draw is the
lottery-weighted average of the values after each outcome. -/
theorem value_eq_sum (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) :
    value G L δ ρ i h = ∑ ω, L.weights ω * valueAfter G L δ ρ i h ω := by
  have h1 : Tendsto (fun T => horizonValue G L δ ρ i (T + 1) h) atTop
      (𝓝 (value G L δ ρ i h)) :=
    (tendsto_horizonValue G L hδ0 hδ1 ρ i h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => horizonValue G L δ ρ i (T + 1) h) atTop
      (𝓝 (∑ ω, L.weights ω * valueAfter G L δ ρ i h ω)) := by
    simp only [horizonValue_succ]
    exact tendsto_finsetSum _ fun ω _ =>
      (tendsto_horizonValueAfter G L hδ0 hδ1 ρ i h ω).const_mul _
  exact tendsto_nhds_unique h1 h2

/-! ### Period-by-period expectations -/

/-- Player `i`'s expected stage payoff `t` periods after the history `h` (period `0` is the
current one), computed by conditioning on the current lottery outcome and action profile. -/
noncomputable def periodExpectation (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (ρ : Profile A Ω) (i : ι) : ℕ → History A Ω → ℝ
  | 0, h => ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a * G.payoff i a
  | t + 1, h => ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a *
      periodExpectation G L ρ i t ((ω, a) :: h)

/-- **The horizon value is the normalized discounted sum of period expectations:**
`horizonValue T h = (1 - δ) * ∑_{t < T} δ ^ t * E[u_i(a_t) | h]`. -/
theorem horizonValue_eq_truncatedValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    (ρ : Profile A Ω) (i : ι) (T : ℕ) (h : History A Ω) :
    horizonValue G L δ ρ i T h = (1 - δ) *
      MathlibExt.DiscountedSum.truncatedValue δ (fun t => periodExpectation G L ρ i t h) T := by
  unfold MathlibExt.DiscountedSum.truncatedValue
  induction T generalizing h with
  | zero => simp [horizonValue_zero]
  | succ T ih =>
    rw [horizonValue_succ, Finset.sum_range_succ']
    simp only [horizonValueAfter, ih, pow_zero, one_mul, periodExpectation, pow_succ]
    have e1 : ∑ k ∈ range T, δ ^ k * δ * ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a *
          periodExpectation G L ρ i k ((ω, a) :: h) =
        ∑ ω, L.weights ω * ∑ a, actionProb ρ h ω a *
          (δ * ∑ k ∈ range T, δ ^ k * periodExpectation G L ρ i k ((ω, a) :: h)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
    rw [← Finset.mul_sum]
    congr 1
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

theorem abs_periodExpectation_le (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (ρ : Profile A Ω)
    (i : ι) {M : ℝ} (hM : ∀ a, |G.payoff i a| ≤ M) (t : ℕ) (h : History A Ω) :
    |periodExpectation G L ρ i t h| ≤ M := by
  induction t generalizing h with
  | zero =>
    exact abs_sum_mul_le (fun ω => L.weights_nonneg ω) L.total_of_fintype fun ω =>
      abs_sum_mul_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) hM
  | succ t ih =>
    exact abs_sum_mul_le (fun ω => L.weights_nonneg ω) L.total_of_fintype fun ω =>
      abs_sum_mul_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) fun a => ih _

/-- **The value is the normalized discounted series of period expectations**,
`(1 - δ) * ∑' t, δ ^ t * E[u_i(a_t) | h]`, for `0 ≤ δ < 1`. -/
theorem value_eq_discountedValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (h : History A Ω) :
    value G L δ ρ i h = (1 - δ) *
      MathlibExt.DiscountedSum.discountedValue δ (fun t => periodExpectation G L ρ i t h) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, |G.payoff i a| ≤ M :=
    ⟨∑ a, |G.payoff i a|, fun a =>
      Finset.single_le_sum (f := fun a => |G.payoff i a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)⟩
  have hs := MathlibExt.DiscountedSum.summable_discounted hδ0 hδ1
    (abs_periodExpectation_le G L ρ i hM · h)
  have ht : Tendsto (fun T => horizonValue G L δ ρ i T h) atTop
      (𝓝 ((1 - δ) * MathlibExt.DiscountedSum.discountedValue δ
        (fun t => periodExpectation G L ρ i t h))) := by
    simp only [horizonValue_eq_truncatedValue]
    exact (hs.hasSum.tendsto_sum_nat).const_mul _
  exact tendsto_nhds_unique (tendsto_horizonValue G L hδ0 hδ1 ρ i h) ht

/-! ### Continuation values depend only on the continuation strategies -/

/-- The finite-horizon values at `h` depend only on what the profile prescribes at histories
that extend `h`. -/
theorem horizonValue_congr (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ)
    {ρ ρ' : Profile A Ω} (i : ι) (T : ℕ) (h : History A Ω)
    (hρ : ∀ (e : History A Ω) j ω, ρ' j (e ++ h) ω = ρ j (e ++ h) ω) :
    horizonValue G L δ ρ' i T h = horizonValue G L δ ρ i T h := by
  induction T generalizing h with
  | zero => rfl
  | succ T ih =>
    simp only [horizonValue_succ, horizonValueAfter, actionProb]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnow : ∀ j, ρ' j h ω = ρ j h ω := fun j => by simpa using hρ [] j ω
    rw [ih ((ω, a) :: h) fun e j ω' => by simpa using hρ (e ++ [(ω, a)]) j ω']
    simp only [hnow]

/-- The expected normalized payoff at `h` depends only on what the profile prescribes at
histories that extend `h`. -/
theorem value_congr (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) (δ : ℝ) {ρ ρ' : Profile A Ω}
    (i : ι) (h : History A Ω) (hρ : ∀ (e : History A Ω) j ω, ρ' j (e ++ h) ω = ρ j (e ++ h) ω) :
    value G L δ ρ' i h = value G L δ ρ i h := by
  unfold value
  simp only [horizonValue_congr G L δ i _ h hρ]

/-- Subgame perfection also rules out profitable deviations at every history before the lottery
is drawn. -/
theorem IsSubgamePerfect.value_update_le {G : StrategicGame ι A} {L : StdSimplex ℝ Ω} {δ : ℝ}
    {ρ : Profile A Ω} (hρ : IsSubgamePerfect G L δ ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : ι)
    (τ : History A Ω → Ω → StdSimplex ℝ (A i)) (h : History A Ω) :
    value G L δ (Function.update ρ i τ) i h ≤ value G L δ ρ i h := by
  rw [value_eq_sum G L hδ0 hδ1, value_eq_sum G L hδ0 hδ1]
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hρ i τ h ω) (L.weights_nonneg ω)

end MathlibExt.GameTheory.PublicLotteryRepeatedGame
