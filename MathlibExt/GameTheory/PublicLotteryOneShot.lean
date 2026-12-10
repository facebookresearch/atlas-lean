/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PublicLotteryRepeatedGame

/-!
# One-shot verification for repeated games with a public lottery

This file proves the verification half of the one-shot deviation principle for the repeated
games of `MathlibExt.GameTheory.PublicLotteryRepeatedGame`, with mixed actions, a public lottery
and arbitrary behavior-strategy deviations.

Throughout, `0 ≤ δ < 1`. Fix a player `i`, a function `v` on public histories (a promised
value before the lottery) that is bounded below, and a function `q` of histories and lottery
outcomes (a promised value after the lottery) with `∑ ω, L ω * q h ω ≤ v h`.
`oneShotValue G δ ρ i v h ω` is the expected normalized stage payoff of `ρ` at `(h, ω)` plus `δ`
times the promised value `v` of the next history. If this is at most `q h ω` at every history and
outcome, then the actual expected normalized payoff of `ρ` after `(h, ω)` is at most `q h ω`. The
proof bounds the finite-horizon expectations by `v h + δ ^ T * B` by induction on the horizon and
passes to the limit; `δ < 1` and the bound on `v` give continuity at infinity, so no optimality of
`v` is assumed. With equalities in place of the inequalities and `v` bounded, `v` and `q` are the
actual values of `ρ`.

The range of `δ` matters: at `δ = 2`, in a game with one action and zero payoffs, the promises
`-(1/2) ^ n` at histories of length `n` satisfy every hypothesis of the verification bound except
`δ < 1`. At the empty history the actual payoff is `0`, above the promise `-1`.

## Main results

* `valueAfter_le_of_oneShotValue_le`: for `0 ≤ δ < 1`, a lower bound on the before-draw promises
  and the one-period inequalities give an upper bound on the actual after-draw payoff.
* `value_eq_and_valueAfter_eq_of_oneShotValue_eq`: for `0 ≤ δ < 1`, if the before-draw promises
  are bounded and the lottery-average and one-period equations hold, both promises equal the
  corresponding payoffs of `ρ`.
* `isSubgamePerfect_of_oneShot`: for `0 ≤ δ < 1`, suppose the before-draw promises are bounded,
  both promise equations hold, and no one-period deviation improves the after-draw payoff at any
  history and outcome. Then the profile is subgame perfect and attains its before-draw promises.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Lemma 153.1
  (one-deviation property for discounted repeated games).
* R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press, 1992,
  Appendix 2.3.B.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PublicLotteryRepeatedGame

open Convexity Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {Ω : Type*} [Fintype Ω]

/-- The one-period value of `ρ` at `(h, ω)` against promised continuation values `v`: player
`i`'s expected normalized stage payoff plus `δ` times the expected promised value of the next
history. -/
noncomputable def oneShotValue (G : StrategicGame ι A) (δ : ℝ) (ρ : Profile A Ω) (i : ι)
    (v : History A Ω → ℝ) (h : History A Ω) (ω : Ω) : ℝ :=
  ∑ a, actionProb ρ h ω a * ((1 - δ) * G.payoff i a + δ * v ((ω, a) :: h))

private theorem tendsto_add_pow_succ_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c B : ℝ) :
    Tendsto (fun T : ℕ => c + δ ^ (T + 1) * B) atTop (𝓝 c) := by
  have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).comp
    (tendsto_add_atTop_nat 1)).mul_const B).const_add c
  simpa [Function.comp_def] using h

/-- The finite-horizon value after the lottery, compared with the one-shot value. -/
private theorem horizonValueAfter_sub_oneShotValue (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (δ : ℝ) (ρ : Profile A Ω) (i : ι) (v : History A Ω → ℝ) (T : ℕ) (h : History A Ω) (ω : Ω) :
    horizonValueAfter G L δ ρ i T h ω - oneShotValue G δ ρ i v h ω =
      ∑ a, actionProb ρ h ω a *
        (δ * (horizonValue G L δ ρ i T ((ω, a) :: h) - v ((ω, a) :: h))) := by
  unfold horizonValueAfter oneShotValue
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Verification by one-period bounds.** Let `0 ≤ δ < 1`, let `v` be bounded below by `-B`,
let `∑ ω, L ω * q h ω ≤ v h`, and suppose that at every history and outcome the one-shot value of
`ρ` against `v` is at most `q h ω`. Then the expected normalized payoff of `ρ` after `(h, ω)` is
at most `q h ω`. -/
theorem valueAfter_le_of_oneShotValue_le (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι) (v : History A Ω → ℝ)
    (q : History A Ω → Ω → ℝ) (hv : ∀ h, ∑ ω, L.weights ω * q h ω ≤ v h)
    (hB : ∀ h, -B ≤ v h) (hstep : ∀ h ω, oneShotValue G δ ρ i v h ω ≤ q h ω)
    (h : History A Ω) (ω : Ω) : valueAfter G L δ ρ i h ω ≤ q h ω := by
  have hafter : ∀ T, (∀ h, horizonValue G L δ ρ i T h ≤ v h + δ ^ T * B) →
      ∀ h ω, horizonValueAfter G L δ ρ i T h ω ≤ q h ω + δ ^ (T + 1) * B := by
    intro T hT h ω
    have hd := horizonValueAfter_sub_oneShotValue G L δ ρ i v T h ω
    have hle : ∑ a, actionProb ρ h ω a *
        (δ * (horizonValue G L δ ρ i T ((ω, a) :: h) - v ((ω, a) :: h))) ≤ δ ^ (T + 1) * B := by
      refine sum_mul_le_of_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) fun a => ?_
      have := hT ((ω, a) :: h)
      rw [pow_succ]
      nlinarith [pow_nonneg hδ0 T]
    linarith [hstep h ω]
  have hT : ∀ T h, horizonValue G L δ ρ i T h ≤ v h + δ ^ T * B := by
    intro T
    induction T with
    | zero => intro h; simp only [horizonValue_zero, pow_zero, one_mul]; linarith [hB h]
    | succ T ih =>
      intro h
      rw [horizonValue_succ]
      calc ∑ ω, L.weights ω * horizonValueAfter G L δ ρ i T h ω
          ≤ ∑ ω, L.weights ω * (q h ω + δ ^ (T + 1) * B) :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hafter T ih h ω) (L.weights_nonneg ω)
        _ = ∑ ω, L.weights ω * q h ω + δ ^ (T + 1) * B := by
            simp only [mul_add, Finset.sum_add_distrib, sum_mul_const L.total_of_fintype]
        _ ≤ v h + δ ^ (T + 1) * B := by linarith [hv h]
  exact le_of_tendsto_of_tendsto' (tendsto_horizonValueAfter G L hδ0 hδ1 ρ i h ω)
    (tendsto_add_pow_succ_mul hδ0 hδ1 (q h ω) B) fun T => hafter T (hT T) h ω

/-- **Promised values that are attained are the actual values.** Let `0 ≤ δ < 1`. If `v` is
bounded, `∑ ω, L ω * q h ω = v h`, and the one-shot value of `ρ` against `v` equals `q h ω`
everywhere, then `v` and `q` are the expected normalized payoffs of `ρ` before and after the
lottery. -/
theorem value_eq_and_valueAfter_eq_of_oneShotValue_eq (G : StrategicGame ι A)
    (L : StdSimplex ℝ Ω) {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ρ : Profile A Ω) (i : ι)
    (v : History A Ω → ℝ) (q : History A Ω → Ω → ℝ) (hv : ∀ h, ∑ ω, L.weights ω * q h ω = v h)
    (hB : ∀ h, |v h| ≤ B) (hstep : ∀ h ω, oneShotValue G δ ρ i v h ω = q h ω) :
    (∀ h, value G L δ ρ i h = v h) ∧ ∀ h ω, valueAfter G L δ ρ i h ω = q h ω := by
  have hafter : ∀ T, (∀ h, |horizonValue G L δ ρ i T h - v h| ≤ δ ^ T * B) →
      ∀ h ω, |horizonValueAfter G L δ ρ i T h ω - q h ω| ≤ δ ^ (T + 1) * B := by
    intro T hT h ω
    rw [← hstep h ω, horizonValueAfter_sub_oneShotValue]
    refine abs_sum_mul_le (actionProb_nonneg ρ h ω) (sum_actionProb ρ h ω) fun a => ?_
    rw [abs_mul, abs_of_nonneg hδ0, pow_succ, mul_comm (δ ^ T) δ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT _) hδ0
  have hT : ∀ T h, |horizonValue G L δ ρ i T h - v h| ≤ δ ^ T * B := by
    intro T
    induction T with
    | zero => intro h; simpa [horizonValue_zero] using hB h
    | succ T ih =>
      intro h
      have hsplit : horizonValue G L δ ρ i (T + 1) h - v h =
          ∑ ω, L.weights ω * (horizonValueAfter G L δ ρ i T h ω - q h ω) := by
        rw [horizonValue_succ, ← hv h, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => (mul_sub _ _ _).symm
      rw [hsplit]
      exact abs_sum_mul_le (fun ω => L.weights_nonneg ω) L.total_of_fintype
        fun ω => hafter T ih h ω
  have hlim : ∀ (c : ℝ) (f : ℕ → ℝ) (k : ℕ), (∀ T, |f T - c| ≤ δ ^ (T + k) * B) →
      Tendsto f atTop (𝓝 c) := by
    intro c f k hf
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun T : ℕ => δ ^ (T + k) * B) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).comp
        (tendsto_add_atTop_nat k)).mul_const B
      simpa [Function.comp_def] using this
    exact squeeze_zero (fun T => norm_nonneg _) (fun T => by simpa using hf T) hg
  refine ⟨fun h => ?_, fun h ω => ?_⟩
  · exact tendsto_nhds_unique (tendsto_horizonValue G L hδ0 hδ1 ρ i h)
      (hlim (v h) _ 0 fun T => by simpa using hT T h)
  · exact tendsto_nhds_unique (tendsto_horizonValueAfter G L hδ0 hδ1 ρ i h ω)
      (hlim (q h ω) _ 1 fun T => hafter T (hT T) h ω)

/-- **One-shot verification of subgame perfection.** Let `0 ≤ δ < 1`. Suppose that for every
player `i` the before-draw promises satisfy `|v i h| ≤ B i` at every history, their after-draw
counterparts satisfy `∑ ω, L ω * q i h ω = v i h`, the profile `σ` attains `q i h ω` in one
period, and no one-period deviation by `i` at any history and lottery outcome beats `q i h ω`.
Then `σ` is subgame perfect against arbitrary behavior-strategy deviations, and `v i h` is its
expected normalized payoff before the draw at `h`. -/
theorem isSubgamePerfect_of_oneShot (G : StrategicGame ι A) (L : StdSimplex ℝ Ω) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (σ : Profile A Ω) (v : ι → History A Ω → ℝ)
    (q : ι → History A Ω → Ω → ℝ) (B : ι → ℝ)
    (hv : ∀ i h, ∑ ω, L.weights ω * q i h ω = v i h) (hB : ∀ i h, |v i h| ≤ B i)
    (heq : ∀ i h ω, oneShotValue G δ σ i (v i) h ω = q i h ω)
    (hdev : ∀ i (τ : History A Ω → Ω → StdSimplex ℝ (A i)) h ω,
      oneShotValue G δ (Function.update σ i τ) i (v i) h ω ≤ q i h ω) :
    IsSubgamePerfect G L δ σ ∧ ∀ i h, value G L δ σ i h = v i h := by
  have hval := fun i => value_eq_and_valueAfter_eq_of_oneShotValue_eq G L hδ0 hδ1 σ i (v i)
    (q i) (hv i) (hB i) (heq i)
  refine ⟨fun i τ h ω => ?_, fun i => (hval i).1⟩
  rw [(hval i).2 h ω]
  exact valueAfter_le_of_oneShotValue_le G L hδ0 hδ1 _ i (v i) (q i) (fun h => (hv i h).le)
    (fun h => (abs_le.mp (hB i h)).1) (hdev i τ) h ω

end MathlibExt.GameTheory.PublicLotteryRepeatedGame
