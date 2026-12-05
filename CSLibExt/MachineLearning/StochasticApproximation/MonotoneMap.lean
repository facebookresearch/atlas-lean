/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation

/-!
# Convergence of asynchronous stochastic approximation for a monotone map

Tsitsiklis (1994), Theorem 2 (p. 189) and its proof (Section 5, pp. 193-195): for the
asynchronous update with nonfuture reads, Assumption 1 (every delayed index `τ i j t` tends to
infinity), Assumption 2 (measurability, and the noise contract `IsCenteredNoise` with the
envelope `A + B * M₁(t) ^ 2`), steps in `[0, 1]`, Assumption 3, and Assumption 4 (`F` monotone,
continuous, with a unique fixed point `xstar`, and `F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r`
for every `r > 0`, shifts taken in every coordinate), if the iterates are bounded almost surely,
then they converge to `xstar` almost surely. Boundedness is a hypothesis, as in the source;
Theorem 1 (`ae_bounded_of_growth`) is one way to supply it. The iteration map is continuous, so
no separate measurability premise is needed.

The proof follows the source. From a bound `xstar - r ≤ x(t) ≤ xstar + r`, the averaged
sequences `U (k + 1) = (U k + F (U k)) / 2` and `L (k + 1) = (L k + F (L k)) / 2` are monotone
(Lemma 4) and converge to `xstar` (Lemma 5). Each coordinate stays below the comparison process
started at `U k` plus the restarted noise (Lemma 6), and once the products of `1 - α` are small
and the restarted noise is small, the box `[L k, U k]` shrinks to `[L (k + 1), U (k + 1)]`
(Lemma 7, `order_box_step`).

`exists_isAsyncIteration_bounded_not_tendsto` shows that the square-summability of the steps
cannot be dropped: with steps `1` and fair `±1` noise every other hypothesis holds, the iterates
are bounded, and almost surely they have no limit. This example is not in the source.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Contraction

namespace Cslib.MachineLearning.StochasticApproximation.MonotoneMap

variable {Ω ι : Type*}

section Order

private theorem mm_a_step_of_le {F : (ι → ℝ) → ι → ℝ}
    {U : ℕ → ι → ℝ}
    (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (k : ℕ) (h : F (U k) ≤ U k) :
    F (U k) ≤ U (k + 1) ∧ U (k + 1) ≤ U k := by
  have e := congrFun (hU k)
  constructor
  · intro i
    have hi : F (U k) i ≤ U k i := h i
    have hei : U (k + 1) i = (U k i + F (U k) i) / 2 := e i
    linarith
  · intro i
    have hi : F (U k) i ≤ U k i := h i
    have hei : U (k + 1) i = (U k i + F (U k) i) / 2 := e i
    linarith

/-- **Lemma 4, upper sequence** (Tsitsiklis 1994, p. 193, eq. (16)). For a monotone map `F`, if
`U (k + 1) = (U k + F (U k)) / 2` for every `k` and `F (U 0) ≤ U 0`, then
`F (U k) ≤ U (k + 1) ≤ U k` for every `k`. -/
theorem apply_le_succ_le_of_avg {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    {U : ℕ → ι → ℝ} (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) (k : ℕ) :
    F (U k) ≤ U (k + 1) ∧ U (k + 1) ≤ U k := by
  induction k with
  | zero => exact mm_a_step_of_le hU 0 h0
  | succ k ih =>
    obtain ⟨hFk, hUk⟩ := ih
    have hle : F (U (k + 1)) ≤ U (k + 1) := le_trans (hmono hUk) hFk
    exact mm_a_step_of_le hU (k + 1) hle

private theorem mm_a_step_of_ge {F : (ι → ℝ) → ι → ℝ}
    {L : ℕ → ι → ℝ}
    (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (k : ℕ) (h : L k ≤ F (L k)) :
    L k ≤ L (k + 1) ∧ L (k + 1) ≤ F (L k) := by
  have e := congrFun (hL k)
  constructor
  · intro i
    have hi : L k i ≤ F (L k) i := h i
    have hei : L (k + 1) i = (L k i + F (L k) i) / 2 := e i
    linarith
  · intro i
    have hi : L k i ≤ F (L k) i := h i
    have hei : L (k + 1) i = (L k i + F (L k) i) / 2 := e i
    linarith

/-- **Lemma 4, lower sequence** (Tsitsiklis 1994, p. 193, eq. (17)). For a monotone map `F`, if
`L (k + 1) = (L k + F (L k)) / 2` for every `k` and `L 0 ≤ F (L 0)`, then
`L k ≤ L (k + 1) ≤ F (L k)` for every `k`. -/
theorem le_succ_le_apply_of_avg {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    {L : ℕ → ι → ℝ} (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) (k : ℕ) :
    L k ≤ L (k + 1) ∧ L (k + 1) ≤ F (L k) := by
  induction k with
  | zero => exact mm_a_step_of_ge hL 0 h0
  | succ k ih =>
    obtain ⟨hLk, hFk⟩ := ih
    have hle : L (k + 1) ≤ F (L (k + 1)) := le_trans hFk (hmono hLk)
    exact mm_a_step_of_ge hL (k + 1) hle

private theorem mm_a_xstar_le_of_avg {F : (ι → ℝ) → ι → ℝ}
    (hmono : Monotone F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    {U : ℕ → ι → ℝ}
    (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) (hlow : xstar ≤ U 0) (k : ℕ) :
    xstar ≤ U k := by
  induction k with
  | zero => exact hlow
  | succ k ih =>
    have hstep := (apply_le_succ_le_of_avg hmono hU h0 k).1
    have h1 : F xstar ≤ U (k + 1) := le_trans (hmono ih) hstep
    rwa [hfix] at h1

private theorem mm_a_antitone_of_avg {F : (ι → ℝ) → ι → ℝ}
    (hmono : Monotone F) {U : ℕ → ι → ℝ}
    (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) : Antitone U :=
  antitone_nat_of_succ_le fun k =>
    (apply_le_succ_le_of_avg hmono hU h0 k).2

/-- **Lemma 5, upper sequence** (Tsitsiklis 1994, p. 193). For a monotone, continuous map `F`
whose only fixed point is `xstar`, if `U (k + 1) = (U k + F (U k)) / 2` for every `k`,
`F (U 0) ≤ U 0` and `xstar ≤ U 0`, then `U k` converges to `xstar`. -/
theorem tendsto_of_avg_of_apply_le {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    (hcont : Continuous F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    {U : ℕ → ι → ℝ} (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) (hlow : xstar ≤ U 0) :
    Tendsto U atTop (𝓝 xstar) := by
  have hanti : Antitone U := mm_a_antitone_of_avg hmono hU h0
  set V : ι → ℝ := fun i => ⨅ k, U k i with hVdef
  have hcoord : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 (V i)) := by
    intro i
    have hmon : Antitone (fun k => U k i) := fun m n h => hanti h i
    have hbdd : BddBelow (Set.range (fun k => U k i)) := by
      refine ⟨xstar i, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (mm_a_xstar_le_of_avg hmono hfix hU h0 hlow k) i
    have hlim := tendsto_atTop_ciInf hmon hbdd
    simpa [hVdef] using hlim
  have hUlim : Tendsto U atTop (𝓝 V) := tendsto_pi_nhds.mpr hcoord
  have hFU : Tendsto (fun k => F (U k)) atTop (𝓝 (F V)) :=
    (hcont.tendsto V).comp hUlim
  have hFcoord : ∀ i, Tendsto (fun k => F (U k) i) atTop (𝓝 (F V i)) :=
    fun i => tendsto_pi_nhds.mp hFU i
  have havg : ∀ i, Tendsto (fun k => (U k i + F (U k) i) / 2) atTop
      (𝓝 ((V i + F V i) / 2)) :=
    fun i => ((hcoord i).add (hFcoord i)).div_const 2
  have hshift : ∀ i, Tendsto (fun k => U (k + 1) i) atTop (𝓝 (V i)) :=
    fun i => (tendsto_add_atTop_iff_nat 1).mpr (hcoord i)
  have hfixV : F V = V := by
    funext i
    have heq : (fun k => U (k + 1) i) =
        fun k => (U k i + F (U k) i) / 2 :=
      funext fun k => congrFun (hU k) i
    have h1 := hshift i
    rw [heq] at h1
    have h2 := havg i
    have hlim := tendsto_nhds_unique h1 h2
    linarith
  have hVstar : V = xstar := huniq V hfixV
  rw [← hVstar]
  exact hUlim

private theorem mm_a_le_xstar_of_avg {F : (ι → ℝ) → ι → ℝ}
    (hmono : Monotone F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    {L : ℕ → ι → ℝ}
    (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) (hup : L 0 ≤ xstar) (k : ℕ) :
    L k ≤ xstar := by
  induction k with
  | zero => exact hup
  | succ k ih =>
    have hstep := (le_succ_le_apply_of_avg hmono hL h0 k).2
    have h1 : L (k + 1) ≤ F xstar := le_trans hstep (hmono ih)
    rwa [hfix] at h1

private theorem mm_a_monotone_of_avg {F : (ι → ℝ) → ι → ℝ}
    (hmono : Monotone F) {L : ℕ → ι → ℝ}
    (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) : Monotone L :=
  monotone_nat_of_le_succ fun k =>
    (le_succ_le_apply_of_avg hmono hL h0 k).1

/-- **Lemma 5, lower sequence** (Tsitsiklis 1994, p. 193). For a monotone, continuous map `F`
whose only fixed point is `xstar`, if `L (k + 1) = (L k + F (L k)) / 2` for every `k`,
`L 0 ≤ F (L 0)` and `L 0 ≤ xstar`, then `L k` converges to `xstar`. -/
theorem tendsto_of_avg_of_le_apply {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    (hcont : Continuous F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    {L : ℕ → ι → ℝ} (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) (hup : L 0 ≤ xstar) :
    Tendsto L atTop (𝓝 xstar) := by
  have hmonL : Monotone L := mm_a_monotone_of_avg hmono hL h0
  set V : ι → ℝ := fun i => ⨆ k, L k i with hVdef
  have hcoord : ∀ i, Tendsto (fun k => L k i) atTop (𝓝 (V i)) := by
    intro i
    have hmon : Monotone (fun k => L k i) := fun m n h => hmonL h i
    have hbdd : BddAbove (Set.range (fun k => L k i)) := by
      refine ⟨xstar i, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (mm_a_le_xstar_of_avg hmono hfix hL h0 hup k) i
    have hlim := tendsto_atTop_ciSup hmon hbdd
    simpa [hVdef] using hlim
  have hLlim : Tendsto L atTop (𝓝 V) := tendsto_pi_nhds.mpr hcoord
  have hFL : Tendsto (fun k => F (L k)) atTop (𝓝 (F V)) :=
    (hcont.tendsto V).comp hLlim
  have hFcoord : ∀ i, Tendsto (fun k => F (L k) i) atTop (𝓝 (F V i)) :=
    fun i => tendsto_pi_nhds.mp hFL i
  have havg : ∀ i, Tendsto (fun k => (L k i + F (L k) i) / 2) atTop
      (𝓝 ((V i + F V i) / 2)) :=
    fun i => ((hcoord i).add (hFcoord i)).div_const 2
  have hshift : ∀ i, Tendsto (fun k => L (k + 1) i) atTop (𝓝 (V i)) :=
    fun i => (tendsto_add_atTop_iff_nat 1).mpr (hcoord i)
  have hfixV : F V = V := by
    funext i
    have heq : (fun k => L (k + 1) i) =
        fun k => (L k i + F (L k) i) / 2 :=
      funext fun k => congrFun (hL k) i
    have h1 := hshift i
    rw [heq] at h1
    have h2 := havg i
    have hlim := tendsto_nhds_unique h1 h2
    linarith
  have hVstar : V = xstar := huniq V hfixV
  rw [← hVstar]
  exact hLlim

end Order

section Pathwise

private theorem mm_b_restart_succ (a w : ℕ → Ω → ℝ) (t₀ n : ℕ) (ω : Ω) :
    restart a w t₀ (n + 1) ω = (1 - a (t₀ + n) ω) * restart a w t₀ n ω +
      a (t₀ + n) ω * w (t₀ + n) ω := by
  simp only [restart]

/-- **Lemma 6, upper comparison** (Tsitsiklis 1994, p. 194, eqs. (20)-(21)). Let `x` follow the
asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`. If
`x t₀ ≤ U` and every state read at a time `t₀ + n` is at most `U`, then at every time `t₀ + n`
each coordinate is at most the comparison process `X(n) = F U i + (U i - F U i) ∏ s < n,
(1 - α i (t₀ + s))` (eq. (21) from `X(0) = U i`) plus the noise restarted at `t₀`. -/
theorem le_add_restart_of_monotone {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    {U : ι → ℝ} (h0 : x t₀ ω ≤ U) (hdel : ∀ i n, delayedState x τ i (t₀ + n) ω ≤ U)
    (i : ι) (n : ℕ) :
    x (t₀ + n) ω i ≤
      F U i + (U i - F U i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω := by
  induction n with
  | zero =>
    have hR0 : restart (α i) (w i) t₀ 0 ω = 0 := rfl
    rw [hR0]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one,
      add_zero]
    linarith [h0 i]
  | succ n ih =>
    have htn : t₀ + (n + 1) = (t₀ + n) + 1 := by omega
    have hstep := hx (t₀ + n) ω i
    rw [htn, hstep, Finset.prod_range_succ, mm_b_restart_succ]
    have hFd : F (delayedState x τ i (t₀ + n) ω) i ≤ F U i := hmono (hdel i n) i
    have ha0 : 0 ≤ α i (t₀ + n) ω := (hα i (t₀ + n)).1
    have ha1 : α i (t₀ + n) ω ≤ 1 := (hα i (t₀ + n)).2
    have h1a : (0 : ℝ) ≤ 1 - α i (t₀ + n) ω := by linarith
    have hIH' : (1 - α i (t₀ + n) ω) * x (t₀ + n) ω i ≤
        (1 - α i (t₀ + n) ω) *
          (F U i + (U i - F U i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
            restart (α i) (w i) t₀ n ω) :=
      mul_le_mul_of_nonneg_left ih h1a
    have hF' : α i (t₀ + n) ω * F (delayedState x τ i (t₀ + n) ω) i ≤
        α i (t₀ + n) ω * F U i :=
      mul_le_mul_of_nonneg_left hFd ha0
    linarith

/-- **Lemma 6, lower comparison** (Tsitsiklis 1994, p. 195, "symmetrical argument"). Let `x`
follow the asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`.
If `L ≤ x t₀` and every state read at a time `t₀ + n` is at least `L`, then at every time
`t₀ + n` each coordinate is at least `F L i + (L i - F L i) ∏ s < n, (1 - α i (t₀ + s))` plus the
noise restarted at `t₀`. -/
theorem add_restart_le_of_monotone {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    {L : ι → ℝ} (h0 : L ≤ x t₀ ω) (hdel : ∀ i n, L ≤ delayedState x τ i (t₀ + n) ω)
    (i : ι) (n : ℕ) :
    F L i + (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω ≤ x (t₀ + n) ω i := by
  induction n with
  | zero =>
    have hR0 : restart (α i) (w i) t₀ 0 ω = 0 := rfl
    rw [hR0]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one,
      add_zero]
    linarith [h0 i]
  | succ n ih =>
    have htn : t₀ + (n + 1) = (t₀ + n) + 1 := by omega
    have hstep := hx (t₀ + n) ω i
    rw [htn, hstep, Finset.prod_range_succ, mm_b_restart_succ]
    have hFd : F L i ≤ F (delayedState x τ i (t₀ + n) ω) i := hmono (hdel i n) i
    have ha0 : 0 ≤ α i (t₀ + n) ω := (hα i (t₀ + n)).1
    have ha1 : α i (t₀ + n) ω ≤ 1 := (hα i (t₀ + n)).2
    have h1a : (0 : ℝ) ≤ 1 - α i (t₀ + n) ω := by linarith
    have hIH' : (1 - α i (t₀ + n) ω) *
          (F L i + (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
            restart (α i) (w i) t₀ n ω) ≤
        (1 - α i (t₀ + n) ω) * x (t₀ + n) ω i :=
      mul_le_mul_of_nonneg_left ih h1a
    have hF' : α i (t₀ + n) ω * F L i ≤
        α i (t₀ + n) ω * F (delayedState x τ i (t₀ + n) ω) i :=
      mul_le_mul_of_nonneg_left hFd ha0
    linarith

/-- **Order box step** (Tsitsiklis 1994, p. 195, Lemma 7 and its symmetric form). For finitely
many coordinates, let `x` follow the asynchronous update with a monotone map `F`. Along a path
`ω` on which the steps lie in `[0, 1]` and have divergent sums, every delayed index tends to
infinity (Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays
within `δ` of `0` in every coordinate, if `L ≤ x t ≤ U` for every `t ≥ T`, then for every late
enough `t`, `(L + F L) / 2 ≤ x t ≤ (U + F U) / 2`. -/
theorem order_box_step [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    {L U : ι → ℝ} {T : ℕ} (hT : ∀ t ≥ T, L ≤ x t ω ∧ x t ω ≤ U) :
    ∃ T', ∀ t ≥ T', (fun i => (L i + F L i) / 2) ≤ x t ω ∧
      x t ω ≤ fun i => (U i + F U i) / 2 := by
  classical
  obtain ⟨s, hs⟩ := (Set.finite_univ : (Set.univ : Set ι).Finite).exists_finset_coe
  have hmem : ∀ i : ι, i ∈ s := by
    intro i
    have h : i ∈ (↑s : Set ι) := by
      rw [hs]
      exact Set.mem_univ i
    exact Finset.mem_coe.mp h
  set G : Finset ℝ :=
    Finset.image (fun i => U i - F U i) s ∪ Finset.image (fun i => F L i - L i) s with hG
  set S : Finset ℝ := insert 1 (Finset.filter (fun g => 0 < g) G) with hS
  have h1S : (1 : ℝ) ∈ S := by
    rw [hS]
    exact Finset.mem_insert_self 1 _
  have hSpos : ∀ g ∈ S, 0 < g := by
    intro g hg
    rw [hS] at hg
    simp only [Finset.mem_insert, Finset.mem_filter] at hg
    rcases hg with rfl | ⟨-, hpos⟩
    · norm_num
    · exact hpos
  have hSne : S.Nonempty := ⟨1, h1S⟩
  have hminpos : 0 < Finset.min' S hSne := hSpos _ (Finset.min'_mem S hSne)
  have hle : ∀ g ∈ S, Finset.min' S hSne ≤ g := fun g hg => Finset.min'_le S g hg
  set δ : ℝ := Finset.min' S hSne / 4 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  have hδU : ∀ i, 0 < U i - F U i → δ ≤ (U i - F U i) / 4 := by
    intro i hi
    rw [hδ]
    have hgi : U i - F U i ∈ S := by
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_filter, hG, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr ⟨Or.inl ⟨i, hmem i, rfl⟩, hi⟩
    have h := hle _ hgi
    linarith
  have hδL : ∀ i, 0 < F L i - L i → δ ≤ (F L i - L i) / 4 := by
    intro i hi
    rw [hδ]
    have hgi : F L i - L i ∈ S := by
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_filter, hG, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr ⟨Or.inr ⟨i, hmem i, rfl⟩, hi⟩
    have h := hle _ hgi
    linarith
  have hdelay : ∀ᶠ t in atTop, ∀ i j, T ≤ τ i j t ω :=
    Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j =>
        (hτ_lim i j).eventually (Filter.eventually_ge_atTop T)
  obtain ⟨Td, hTd⟩ := Filter.eventually_atTop.mp hdelay
  obtain ⟨TW, hTW⟩ := hW δ hδ0
  set t₀ := max (max T Td) TW with ht₀def
  have ht₀T : T ≤ t₀ := by
    rw [ht₀def]
    exact le_trans (le_max_left T Td) (le_max_left (max T Td) TW)
  have ht₀Td : Td ≤ t₀ := by
    rw [ht₀def]
    exact le_trans (le_max_right T Td) (le_max_left (max T Td) TW)
  have ht₀TW : TW ≤ t₀ := by
    rw [ht₀def]
    exact le_max_right (max T Td) TW
  have h0U : x t₀ ω ≤ U := (hT t₀ ht₀T).2
  have h0L : L ≤ x t₀ ω := (hT t₀ ht₀T).1
  have hdelU : ∀ i n, delayedState x τ i (t₀ + n) ω ≤ U := by
    intro i n j
    change x (τ i j (t₀ + n) ω) ω j ≤ U j
    have hτT : T ≤ τ i j (t₀ + n) ω := hTd (t₀ + n) (by omega) i j
    exact (hT _ hτT).2 j
  have hdelL : ∀ i n, L ≤ delayedState x τ i (t₀ + n) ω := by
    intro i n j
    change L j ≤ x (τ i j (t₀ + n) ω) ω j
    have hτT : T ≤ τ i j (t₀ + n) ω := hTd (t₀ + n) (by omega) i j
    exact (hT _ hτT).1 j
  have hUp : ∀ i n, x (t₀ + n) ω i ≤
      F U i + (U i - F U i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω :=
    fun i n => le_add_restart_of_monotone hx hmono hα h0U hdelU i n
  have hLo : ∀ i n, F L i + (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω ≤ x (t₀ + n) ω i :=
    fun i n => add_restart_le_of_monotone hx hmono hα h0L hdelL i n
  have hprod : ∀ i, Tendsto
      (fun n => ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω)) atTop (𝓝 0) :=
    fun i => tendsto_prod_one_sub_of_tendsto_sum (hα i) (hα_div i) t₀
  have h1i : ∀ i, ∀ᶠ n in atTop,
      ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) < 1 / 4 :=
    fun i => (hprod i).eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have hUnif : ∀ᶠ n in atTop, ∀ i,
      ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) ≤ 1 / 4 :=
    Filter.eventually_all.mpr fun i => (h1i i).mono fun n hn => le_of_lt hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hUnif
  refine ⟨t₀ + N, fun t ht => ?_⟩
  have htt0 : t₀ ≤ t := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le htt0
  have hnN : N ≤ n := by omega
  have htT : T ≤ t₀ + n := by omega
  constructor
  · intro i
    change (L i + F L i) / 2 ≤ x (t₀ + n) ω i
    by_cases hgap : 0 < F L i - L i
    · have hP := hN n hnN i
      have hR := hTW i t₀ ht₀TW n
      have hRge := (abs_le.mp hR).1
      have hLo' := hLo i n
      have hGP : (L i - F L i) / 4 ≤
          (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) := by
        have h := mul_le_mul_of_nonneg_left hP (le_of_lt hgap)
        have hlink : (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) =
            -((F L i - L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω)) := by
          ring
        linarith
      have hδ := hδL i hgap
      linarith
    · push Not at hgap
      have hbox := (hT _ htT).1 i
      have havg : (L i + F L i) / 2 ≤ L i := by linarith
      exact le_trans havg hbox
  · intro i
    change x (t₀ + n) ω i ≤ (U i + F U i) / 2
    by_cases hgap : 0 < U i - F U i
    · have hP := hN n hnN i
      have hR := hTW i t₀ ht₀TW n
      have hRle := (abs_le.mp hR).2
      have hUp' := hUp i n
      have hGP : (U i - F U i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) ≤
          (U i - F U i) / 4 := by
        have h := mul_le_mul_of_nonneg_left hP (le_of_lt hgap)
        linarith
      have hδ := hδU i hgap
      linarith
    · push Not at hgap
      have hbox := (hT _ htT).2 i
      have havg : U i ≤ (U i + F U i) / 2 := by linarith
      exact le_trans hbox havg

/-- **Theorem 2 along one path** (Tsitsiklis 1994, proof of Theorem 2, pp. 193-195). For
finitely many coordinates, let `x` follow the asynchronous update with a monotone, continuous
map `F` whose only fixed point is `xstar` and with `F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r`
for every `x` and `r > 0` (Assumption 4). Along a path `ω` on which the steps lie in `[0, 1]`
and have divergent sums, every delayed index tends to infinity, for every `δ > 0` the noise
restarted at any late enough time stays within `δ` of `0` in every coordinate, and the iterates
are bounded, `x(t)` converges to `xstar`. -/
theorem tendsto_of_monotone_of_restart_tail [Finite ι] {F : (ι → ℝ) → ι → ℝ}
    {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {xstar : ι → ℝ}
    (hx : IsAsyncIteration F α w τ x) (hmono : Monotone F) (hcont : Continuous F)
    (hfix : F xstar = xstar) (huniq : ∀ y, F y = y → y = xstar)
    (h4d : ∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
      F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
      F (fun i => y i + r) ≤ fun i => F y i + r)
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hbdd : ∃ K, ∀ t i, |x t ω i| ≤ K) :
    Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  obtain ⟨K, hK⟩ := hbdd
  classical
  have hSnonneg : ∀ i ∈ Set.finite_univ.toFinset, (0 : ℝ) ≤ |xstar i| :=
    fun i _ => abs_nonneg _
  have hleS : ∀ i : ι, |xstar i| ≤ ∑ j ∈ Set.finite_univ.toFinset, |xstar j| :=
    fun i => Finset.single_le_sum hSnonneg
      ((Set.Finite.mem_toFinset Set.finite_univ).mpr (Set.mem_univ i))
  set r : ℝ := |K| + ∑ i ∈ Set.finite_univ.toFinset, |xstar i| + 1 with hrdef
  have hr : 0 < r := by
    rw [hrdef]
    have h1 : (0 : ℝ) ≤ |K| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ ∑ i ∈ Set.finite_univ.toFinset, |xstar i| :=
      Finset.sum_nonneg hSnonneg
    linarith
  set U : ℕ → ι → ℝ :=
    Nat.rec (motive := fun _ => ι → ℝ) (fun i => xstar i + r)
      (fun _ prev => fun i => (prev i + F prev i) / 2) with hUdef
  set L : ℕ → ι → ℝ :=
    Nat.rec (motive := fun _ => ι → ℝ) (fun i => xstar i - r)
      (fun _ prev => fun i => (prev i + F prev i) / 2) with hLdef
  have hU0 : U 0 = fun i => xstar i + r := rfl
  have hL0 : L 0 = fun i => xstar i - r := rfl
  have hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2 := fun k => rfl
  have hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2 := fun k => rfl
  have hfixi : ∀ i, F xstar i = xstar i := fun i => congrFun hfix i
  have h4 := h4d xstar r hr
  have h0U : F (U 0) ≤ U 0 := by
    rw [hU0]
    refine le_trans h4.2.2 ?_
    intro i
    change F xstar i + r ≤ xstar i + r
    rw [hfixi i]
  have h0L : L 0 ≤ F (L 0) := by
    rw [hL0]
    refine le_trans ?_ h4.1
    intro i
    change xstar i - r ≤ F xstar i - r
    rw [hfixi i]
  have hlow : xstar ≤ U 0 := by
    rw [hU0]
    intro i
    change xstar i ≤ xstar i + r
    linarith [hr]
  have hup : L 0 ≤ xstar := by
    rw [hL0]
    intro i
    change xstar i - r ≤ xstar i
    linarith [hr]
  have hUtend :=
    tendsto_of_avg_of_apply_le (U := U) hmono hcont hfix huniq hU h0U hlow
  have hLtend :=
    tendsto_of_avg_of_le_apply (L := L) hmono hcont hfix huniq hL h0L hup
  have hbox : ∀ k, ∃ T, ∀ t ≥ T, L k ≤ x t ω ∧ x t ω ≤ U k := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun t _ => ⟨fun i => ?_, fun i => ?_⟩⟩
      · rw [hL0]
        have habs : |x t ω i| ≤ K := hK t i
        have hxlo : -K ≤ x t ω i := (abs_le.mp habs).1
        have hK1 : K ≤ |K| := le_abs_self _
        rw [hrdef]
        linarith [hleS i, le_abs_self (xstar i)]
      · rw [hU0]
        have habs : |x t ω i| ≤ K := hK t i
        have hxhi : x t ω i ≤ K := (abs_le.mp habs).2
        have hK1 : K ≤ |K| := le_abs_self _
        rw [hrdef]
        linarith [hleS i, neg_abs_le (xstar i)]
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨T', hT'⟩ := order_box_step hx hmono hα hα_div hτ_lim hW hT
      refine ⟨T', ?_⟩
      rwa [← hL k, ← hU k] at hT'
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun t => x t ω i) atTop (𝓝 (xstar i))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hUi : Tendsto (fun k => U k i) atTop (𝓝 (xstar i)) :=
    (tendsto_pi_nhds.mp hUtend) i
  have hLi : Tendsto (fun k => L k i) atTop (𝓝 (xstar i)) :=
    (tendsto_pi_nhds.mp hLtend) i
  obtain ⟨kU, hkU⟩ := (Metric.tendsto_nhds.mp hUi ε hε).exists
  obtain ⟨kL, hkL⟩ := (Metric.tendsto_nhds.mp hLi ε hε).exists
  obtain ⟨TU, hTU⟩ := hbox kU
  obtain ⟨TL, hTL⟩ := hbox kL
  rw [Real.dist_eq, abs_lt] at hkU hkL
  obtain ⟨_, hkU2⟩ := hkU
  obtain ⟨hkL1, _⟩ := hkL
  filter_upwards [eventually_atTop.mpr ⟨TU, fun t ht => (hTU t ht).2 i⟩,
    eventually_atTop.mpr ⟨TL, fun t ht => (hTL t ht).1 i⟩] with t hxU hxL
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Pathwise

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {xstar : ι → ℝ} {A B C : ℝ}

/-- **Tsitsiklis (1994), Theorem 2.** On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`) and Assumption 4 (`F` monotone and continuous, `xstar` its unique fixed point, and
`F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r` for every `x` and `r > 0`). If the iterates are
bounded almost surely, then almost surely `x(t)` converges to `xstar`. -/
theorem ae_tendsto_of_monotone
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hmono : Monotone F) (hcont : Continuous F) (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    (h4d : ∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
      F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
      F (fun i => y i + r) ≤ fun i => F y i + r)
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  have hx_adapted :=
    hx.stronglyAdapted hcont.measurable hx0 hα_adapted hw_meas hτ_meas hτ_le
  have htail :=
    ae_uniform_tail_restart_of_bounded hx_adapted hw_meas hα_adapted hw hα01
      hα_div hα_sq hbdd
  filter_upwards [hbdd, htail, hα01, hα_div, hτ_lim] with ω hbddω hW hα01ω
    hα_divω hτ_limω
  exact tendsto_of_monotone_of_restart_tail hx hmono hcont hfix huniq h4d
    hα01ω hα_divω hτ_limω hW hbddω

end Main

section Boundary

private noncomputable def mm_d_mu : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private def mm_d_F : (Unit → ℝ) → Unit → ℝ := 0

private def mm_d_alpha : Unit → ℕ → (ℕ → Bool) → ℝ := fun _ _ _ => 1

private def mm_d_w : Unit → ℕ → (ℕ → Bool) → ℝ :=
  fun _ t ω => if ω (t + 1) then 1 else -1

private def mm_d_tau : Unit → Unit → ℕ → (ℕ → Bool) → ℕ := fun _ _ t _ => t

private def mm_d_x : ℕ → (ℕ → Bool) → Unit → ℝ :=
  fun t ω _ => if t = 0 then 0 else if ω t then 1 else -1

private theorem mm_d_x_zero (ω : ℕ → Bool) (i : Unit) : mm_d_x 0 ω i = 0 := by
  unfold mm_d_x
  simp

private theorem mm_d_x_succ (t : ℕ) (ω : ℕ → Bool) (i : Unit) :
    mm_d_x (t + 1) ω i = mm_d_w i t ω := by
  unfold mm_d_x mm_d_w
  simp

private theorem mm_d_iter :
    IsAsyncIteration mm_d_F mm_d_alpha mm_d_w mm_d_tau mm_d_x := by
  unfold IsAsyncIteration delayedState mm_d_F mm_d_alpha mm_d_tau
  intro t ω i
  simp only [Pi.zero_apply, mm_d_x_succ]
  ring

private theorem mm_d_tau_le (i j : Unit) (t : ℕ) (ω : ℕ → Bool) :
    mm_d_tau i j t ω ≤ t := by
  unfold mm_d_tau
  exact le_rfl

private theorem mm_d_tau_tendsto (i j : Unit) (ω : ℕ → Bool) :
    Tendsto (fun t => mm_d_tau i j t ω) atTop atTop := by
  unfold mm_d_tau
  exact tendsto_id

private theorem mm_d_tau_meas (m : MeasurableSpace (ℕ → Bool)) (i j : Unit) (t : ℕ) :
    Measurable[m] (mm_d_tau i j t) := by
  unfold mm_d_tau
  exact measurable_const

private theorem mm_d_x0_meas (m : MeasurableSpace (ℕ → Bool)) :
    StronglyMeasurable[m] (mm_d_x 0) := by
  have h0 : mm_d_x 0 = fun _ _ => (0 : ℝ) := by
    funext ω i
    exact mm_d_x_zero ω i
  rw [h0]
  exact stronglyMeasurable_const

private theorem mm_d_alpha_adapted {m0 : MeasurableSpace (ℕ → Bool)}
    (ℱ : Filtration ℕ m0) (i : Unit) : StronglyAdapted ℱ (mm_d_alpha i) := by
  intro t
  unfold mm_d_alpha
  exact stronglyMeasurable_const

private theorem mm_d_alpha_mem (i : Unit) (t : ℕ) (ω : ℕ → Bool) :
    mm_d_alpha i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mm_d_alpha
  exact ⟨zero_le_one, le_rfl⟩

private theorem mm_d_alpha_div (i : Unit) (ω : ℕ → Bool) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, mm_d_alpha i t ω) atTop atTop := by
  unfold mm_d_alpha
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact tendsto_natCast_atTop_atTop

private theorem mm_d_alpha_sq (i : Unit) (ω : ℕ → Bool) (n : ℕ) :
    ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 = (n : ℝ) := by
  unfold mm_d_alpha
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem mm_d_F_mono : Monotone mm_d_F := by
  intro _ _ _
  unfold mm_d_F
  exact le_rfl

private theorem mm_d_F_cont : Continuous mm_d_F := continuous_const

private theorem mm_d_F_fix : mm_d_F 0 = 0 := by
  rfl

private theorem mm_d_F_uniq (y : Unit → ℝ) (h : mm_d_F y = y) : y = 0 := h.symm

private theorem mm_d_F_4d (y : Unit → ℝ) (r : ℝ) (hr : 0 < r) :
    (fun i => mm_d_F y i - r) ≤ mm_d_F (fun i => y i - r) ∧
      mm_d_F (fun i => y i - r) ≤ mm_d_F (fun i => y i + r) ∧
      mm_d_F (fun i => y i + r) ≤ fun i => mm_d_F y i + r := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (0 : ℝ) - r ≤ 0
    exact sub_nonpos.mpr hr.le
  · intro i
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · intro i
    change (0 : ℝ) ≤ 0 + r
    exact le_add_of_nonneg_right hr.le

private theorem mm_d_bounded (t : ℕ) (ω : ℕ → Bool) (i : Unit) :
    |mm_d_x t ω i| ≤ 1 := by
  unfold mm_d_x
  by_cases ht : t = 0
  · simp_all
  · by_cases h : ω t <;> simp_all

private theorem mm_d_not_tendsto_zero (ω : ℕ → Bool) :
    ¬Tendsto (fun t => mm_d_x t ω) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun t => mm_d_x t ω ()) atTop (𝓝 0) :=
    ((continuous_apply ()).tendsto 0).comp h
  have h2 : Tendsto (fun t => ‖mm_d_x t ω ()‖) atTop (𝓝 0) := by
    have h3 := h1.norm
    simpa using h3
  have hev := h2.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have h3 := hN (N + 1) (by omega : N ≤ N + 1)
  rw [mm_d_x_succ] at h3
  unfold mm_d_w at h3
  by_cases h : ω (N + 1) <;> simp_all <;> norm_num at h3

private noncomputable def mm_db_base : ℕ → Measure Bool :=
  fun _ => (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private theorem mm_db_add_halves : (2⁻¹ : ENNReal) + 2⁻¹ = 1 := by
  have h2 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h := ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [ENNReal.ofReal_ofNat] at h
    rw [← h]
    congr 1
    norm_num
  rw [h2, ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h12]
  exact ENNReal.ofReal_one

private theorem mm_db_factor :
    IsProbabilityMeasure ((2⁻¹ : ENNReal) •
      (Measure.dirac true + Measure.dirac false)) := by
  refine ⟨?_⟩
  have h1 : (Measure.dirac true : Measure Bool) Set.univ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ true)
  have h2 : (Measure.dirac false : Measure Bool) Set.univ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ false)
  rw [smul_apply, add_apply, h1, h2, smul_eq_mul, mul_add, mul_one]
  exact mm_db_add_halves

private theorem mm_db_prob : IsProbabilityMeasure mm_d_mu :=
  @Measure.instIsProbabilityMeasureForallInfinitePi ℕ (fun _ => Bool) _
    mm_db_base (fun _ => mm_db_factor)

private theorem mm_db_mu_univ : mm_d_mu Set.univ = 1 := by
  obtain ⟨h⟩ := mm_db_prob
  exact h

private theorem mm_db_finite : IsFiniteMeasure mm_d_mu := by
  refine ⟨?_⟩
  rw [mm_db_mu_univ]
  exact ENNReal.one_lt_top

private theorem mm_db_hfac (j : ℕ) (b : Bool) :
    mm_db_base j {b} = (2⁻¹ : ENNReal) := by
  have dtt : (Measure.dirac true : Measure Bool) {true} = 1 :=
    Measure.dirac_apply_of_mem (by simp)
  have dff : (Measure.dirac false : Measure Bool) {false} = 1 :=
    Measure.dirac_apply_of_mem (by simp)
  have dtf : (Measure.dirac true : Measure Bool) {false} = 0 := by
    rw [Measure.dirac_apply' true (measurableSet_singleton false)]
    simp
  have dft : (Measure.dirac false : Measure Bool) {true} = 0 := by
    rw [Measure.dirac_apply' false (measurableSet_singleton true)]
    simp
  change ((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)) {b}
    = 2⁻¹
  rw [smul_apply, add_apply]
  cases b
  · rw [dtf, dff]
    simp [smul_eq_mul]
  · rw [dtt, dft]
    simp [smul_eq_mul]

private theorem mm_db_w_meas (i : Unit) (t : ℕ) :
    StronglyMeasurable[MeasureTheory.Filtration.piLE (t + 1)]
      (mm_d_w i t) := by
  rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  have hcomp : mm_d_w i t = (fun y : ∀ _ : ↥(Finset.Iic (t + 1)), Bool =>
      if y ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩ then (1 : ℝ)
      else -1) ∘ Preorder.frestrictLe (t + 1) := by
    funext ω
    simp only [mm_d_w, Function.comp_apply, Preorder.frestrictLe_apply]
    rfl
  rw [hcomp]
  apply Measurable.stronglyMeasurable
  have hfrom : Measurable[MeasurableSpace.comap ((Preorder.frestrictLe (t + 1) :
      (ℕ → Bool) → ∀ _ : ↥(Finset.Iic (t + 1)), Bool)) inferInstance]
      ((Preorder.frestrictLe (t + 1) : (ℕ → Bool) →
      ∀ _ : ↥(Finset.Iic (t + 1)), Bool)) := fun u hu => ⟨u, hu, rfl⟩
  apply Measurable.comp _ hfrom
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet ((fun y : ∀ _ : ↥(Finset.Iic (t + 1)), Bool =>
    y ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩) ⁻¹' {true})
  exact measurable_pi_apply _ (measurableSet_singleton true)

private theorem mm_db_factor_int :
    ∫ b : Bool, (if b then (1 : ℝ) else -1)
      ∂((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false))
      = 0 := by
  have hint1 : MeasureTheory.Integrable
      (fun b : Bool => if b then (1 : ℝ) else -1) (Measure.dirac true) :=
    MeasureTheory.integrable_dirac (by simp)
  have hint2 : MeasureTheory.Integrable
      (fun b : Bool => if b then (1 : ℝ) else -1) (Measure.dirac false) :=
    MeasureTheory.integrable_dirac (by simp)
  rw [MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_add_measure hint1 hint2,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private theorem mm_db_w_integral (i : Unit) (t : ℕ) :
    ∫ ω : ℕ → Bool, mm_d_w i t ω ∂mm_d_mu = 0 := by
  change ∫ ω : ℕ → Bool, mm_d_w i t ω
    ∂MeasureTheory.Measure.infinitePi mm_db_base = 0
  have hweq : (fun ω : ℕ → Bool => mm_d_w i t ω) = fun ω =>
      (fun b : Bool => if b then (1 : ℝ) else -1) (ω (t + 1)) := by
    funext ω
    unfold mm_d_w
    rfl
  have hgmeas : Measurable (fun b : Bool => if b then (1 : ℝ)
      else -1) := by
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet ({true} : Set Bool)
    exact measurableSet_singleton true
  have hmap : ∫ ω : ℕ → Bool, (fun b : Bool => if b then (1 : ℝ) else -1)
      (ω (t + 1)) ∂MeasureTheory.Measure.infinitePi mm_db_base =
      ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂MeasureTheory.Measure.map
        (fun ω : ℕ → Bool => ω (t + 1))
        (MeasureTheory.Measure.infinitePi mm_db_base) := by
    have hf : AEMeasurable (fun ω : ℕ → Bool => ω (t + 1))
        (MeasureTheory.Measure.infinitePi mm_db_base) :=
      (measurable_pi_apply (t + 1)).aemeasurable
    have hg : AEStronglyMeasurable
        (fun b : Bool => if b then (1 : ℝ) else -1)
        (MeasureTheory.Measure.map (fun ω : ℕ → Bool => ω (t + 1))
          (MeasureTheory.Measure.infinitePi mm_db_base)) :=
      hgmeas.aestronglyMeasurable
    exact (MeasureTheory.integral_map hf hg).symm
  rw [hweq, hmap, @MeasureTheory.Measure.infinitePi_map_eval _ _ _
    mm_db_base (fun _ => mm_db_factor) (t + 1)]
  exact mm_db_factor_int

private theorem mm_db_centered (i : Unit) (t : ℕ) : IsCenteredNoise
    (MeasureTheory.Filtration.piLE t) mm_d_mu (mm_d_w i t)
    (fun ω => 1 + 0 * runMax (fun _ => 1) (fun s => mm_d_x s ω) t ^ 2) := by
  have hle2 := MeasureTheory.Filtration.le
    (@MeasureTheory.Filtration.piLE ℕ _ (fun _ => Bool) _) t
  have hsig : MeasureTheory.SigmaFinite (mm_d_mu.trim hle2) :=
    @MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _ _
      (@MeasureTheory.isFiniteMeasure_trim _ _ _ _ hle2 mm_db_finite)
  have hIcc : ∀ᵐ ω ∂mm_d_mu, mm_d_w i t ω ∈ Set.Icc (-1 : ℝ) 1 := by
    apply Eventually.of_forall
    intro ω
    rw [Set.mem_Icc]
    unfold mm_d_w
    by_cases h : ω (t + 1) <;> simp_all
  have hwmeas_ambient : Measurable (mm_d_w i t) := by
    have hcomp : mm_d_w i t = (fun b : Bool => if b then (1 : ℝ)
      else -1) ∘ (fun ω : ℕ → Bool => ω (t + 1)) := by
      funext ω
      unfold mm_d_w
      rfl
    rw [hcomp]
    have hgmeas : Measurable (fun b : Bool => if b then (1 : ℝ)
        else -1) := by
      apply Measurable.ite _ measurable_const measurable_const
      change MeasurableSet ({true} : Set Bool)
      exact measurableSet_singleton true
    exact hgmeas.comp (measurable_pi_apply (t + 1))
  have hAES : MeasureTheory.AEStronglyMeasurable (mm_d_w i t) mm_d_mu :=
    hwmeas_ambient.aestronglyMeasurable
  have hw2 : MeasureTheory.MemLp (mm_d_w i t) 2 mm_d_mu :=
    @MeasureTheory.memLp_of_bounded _ _ _ mm_db_finite _ _ _ hIcc hAES 2
  have hdisj : Disjoint (Finset.Iic t) ({t + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Iic] at hj1
    rw [Finset.mem_singleton] at hj2
    omega
  have hiInd := @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ => Bool)
    _ (fun _ => Bool) _ mm_db_base (fun _ => mm_db_factor) (fun _ => id)
    (fun _ => measurable_id)
  have hmeas2 : ∀ k : ℕ, Measurable ((fun (j : ℕ) (ω : ℕ → Bool) =>
      (fun _ => id) j (ω j)) k) :=
    fun k => measurable_id.comp (measurable_pi_apply k)
  have hIndepFun := ProbabilityTheory.iIndepFun.indepFun_finset
    (Finset.Iic t) ({t + 1} : Finset ℕ) hdisj hiInd hmeas2
  have hIndep :=
    (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp hIndepFun
  have hIndep2 : ProbabilityTheory.Indep (MeasurableSpace.comap
      (fun (a : ℕ → Bool) (j : ↥(Finset.Iic t)) => a ↑j)
      MeasurableSpace.pi)
      (MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) MeasurableSpace.pi)
      mm_d_mu :=
    hIndep
  have hF : (fun (a : ℕ → Bool) (j : ↥(Finset.Iic t)) => a ↑j) =
      Preorder.frestrictLe t := by
    funext a j
    exact (Preorder.frestrictLe_apply t a j).symm
  rw [hF] at hIndep2
  have hIndep3 : ProbabilityTheory.Indep (MeasureTheory.Filtration.piLE t)
      (MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) MeasurableSpace.pi)
      mm_d_mu := by
    convert hIndep2 using 1
    exact MeasureTheory.Filtration.piLE_eq_comap_frestrictLe t
  have hIndepS := ProbabilityTheory.Indep.symm hIndep3
  have hGmeas : Measurable (fun (a : ℕ → Bool)
      (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have hle1 := measurable_iff_comap_le.mp hGmeas
  have hwG : StronglyMeasurable[MeasurableSpace.comap (fun (a : ℕ → Bool)
      (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) inferInstance] (mm_d_w i t) := by
    have hcomp : mm_d_w i t = (fun y : ∀ _ : ↥(({t + 1} : Finset ℕ)),
        Bool => if y ⟨t + 1, Finset.mem_singleton_self _⟩ then (1 : ℝ)
        else -1) ∘ fun (a : ℕ → Bool) (j : ↥(({t + 1} : Finset ℕ))) =>
        a ↑j := by
      funext ω
      simp only [mm_d_w, Function.comp_apply]
    rw [hcomp]
    apply Measurable.stronglyMeasurable
    have hfrom : Measurable[MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) inferInstance]
        (fun (a : ℕ → Bool) (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) :=
      fun u hu => ⟨u, hu, rfl⟩
    apply Measurable.comp _ hfrom
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet ((fun y : ∀ _ : ↥(({t + 1} : Finset ℕ)), Bool =>
      y ⟨t + 1, Finset.mem_singleton_self _⟩) ⁻¹' {true})
    exact measurable_pi_apply _ (measurableSet_singleton true)
  have hcond : mm_d_mu[mm_d_w i t | MeasureTheory.Filtration.piLE t]
      =ᵐ[mm_d_mu] fun _ => ∫ ω : ℕ → Bool, mm_d_w i t ω ∂mm_d_mu :=
    @MeasureTheory.condExp_indep_eq _ _ _ _ _ _ _ _ _ _ hle1 hle2 hsig
      hwG hIndepS
  have hmean : mm_d_mu[mm_d_w i t | MeasureTheory.Filtration.piLE t]
      =ᵐ[mm_d_mu] 0 := by
    rw [mm_db_w_integral i t] at hcond
    exact hcond
  have hw2sq : (fun ω : ℕ → Bool => (mm_d_w i t ω) ^ 2) =
      fun _ => (1 : ℝ) := by
    funext ω
    unfold mm_d_w
    by_cases h : ω (t + 1) <;> simp_all
  have hB : (fun ω : ℕ → Bool => 1 + 0 * runMax (fun _ => 1)
      (fun s => mm_d_x s ω) t ^ 2) = fun _ => (1 : ℝ) := by
    funext ω
    simp
  have hconst : mm_d_mu[fun _ => (1 : ℝ) | MeasureTheory.Filtration.piLE t]
      = fun _ => (1 : ℝ) :=
    @MeasureTheory.condExp_const _ _ _ _ _ _ _ hle2 _ mm_db_finite
  have hsq : mm_d_mu[fun ω : ℕ → Bool => (mm_d_w i t ω) ^ 2 |
      MeasureTheory.Filtration.piLE t] ≤ᵐ[mm_d_mu] (fun ω : ℕ → Bool =>
      1 + 0 * runMax (fun _ => 1) (fun s => mm_d_x s ω) t ^ 2) := by
    rw [hw2sq, hB, hconst]
  exact @IsCenteredNoise.of_memLp _ _ _ mm_db_finite _ _ _ hw2 hmean hsq

private theorem mm_db_nosq :
    ¬∃ C : ℝ, ∀ᵐ ω ∂mm_d_mu, ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : {ω : ℕ → Bool | ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C} ∈ MeasureTheory.ae mm_d_mu := hC
  rw [MeasureTheory.mem_ae_iff] at hmem
  have hne : {ω : ℕ → Bool | ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C} ≠ ∅ := by
    intro hemp
    rw [hemp, Set.compl_empty, mm_db_mu_univ] at hmem
    exact one_ne_zero hmem
  obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle := hω₀ () n
  rw [mm_d_alpha_sq] at hle
  exact absurd (lt_of_le_of_lt hle hn) (lt_irrefl _)

private def mm_db_E (N : ℕ) (b : Bool) : Set (ℕ → Bool) :=
  {ω | ∀ t, N ≤ t → ω t = b}

private theorem mm_db_E_null (N : ℕ) (b : Bool) :
    mm_d_mu (mm_db_E N b) = 0 := by
  have h2half : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h := ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [ENNReal.ofReal_ofNat] at h
    rw [← h]
    congr 1
    norm_num
  have hpow : Filter.Tendsto (fun k => (2⁻¹ : ENNReal) ^ k) Filter.atTop
      (nhds 0) := by
    rw [h2half]
    have hreal := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcomp : Filter.Tendsto
        (ENNReal.ofReal ∘ fun k => (1 / 2 : ℝ) ^ k) Filter.atTop
        (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hcomp
    have hfun : (ENNReal.ofReal ∘ fun k => (1 / 2 : ℝ) ^ k) =
        fun k => (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
      funext k
      simp only [Function.comp_apply,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [hfun] at hcomp
    exact hcomp
  have hle : ∀ k : ℕ, mm_d_mu (mm_db_E N b) ≤ (2⁻¹ : ENNReal) ^ k := by
    intro k
    have hsub : mm_db_E N b ⊆ ((↑(Finset.Ico N (N + k)) : Set ℕ).pi
        fun _ => ({b} : Set Bool)) := by
      intro ω hω
      simp only [mm_db_E, Set.mem_ofPred_eq] at hω
      rw [Set.mem_pi]
      intro j hj
      exact Set.mem_singleton_iff.mpr
        (hω j (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).1)
    have hpi := @MeasureTheory.Measure.infinitePi_pi ℕ (fun _ => Bool) _
      mm_db_base (fun _ => mm_db_factor) (Finset.Ico N (N + k))
      (fun _ => ({b} : Set Bool)) (fun j _ => measurableSet_singleton b)
    have hprod : ∏ j ∈ Finset.Ico N (N + k), mm_db_base j {b} =
        (2⁻¹ : ENNReal) ^ k := by
      rw [Finset.prod_congr rfl (fun j _ => mm_db_hfac j b),
        Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
    calc mm_d_mu (mm_db_E N b)
        ≤ mm_d_mu ((↑(Finset.Ico N (N + k)) : Set ℕ).pi fun _ =>
          ({b} : Set Bool)) := measure_mono hsub
      _ = ∏ j ∈ Finset.Ico N (N + k), mm_db_base j {b} := hpi
      _ = (2⁻¹ : ENNReal) ^ k := hprod
  have h0 : mm_d_mu (mm_db_E N b) ≤ 0 :=
    ge_of_tendsto hpow (Filter.Eventually.of_forall hle)
  exact le_antisymm h0 zero_le

private theorem mm_db_T_null :
    mm_d_mu {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} = 0 := by
  have hunion : {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} =
      ⋃ N, ⋃ b, mm_db_E N b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mm_db_E]
  rw [hunion]
  apply MeasureTheory.measure_iUnion_null
  intro N
  apply MeasureTheory.measure_iUnion_null
  intro b
  exact mm_db_E_null N b

private theorem mm_db_conv_imp_mem (ω : ℕ → Bool) (l : Unit → ℝ)
    (h : Tendsto (fun t => mm_d_x t ω) atTop (𝓝 l)) :
    ω ∈ {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} := by
  have hcoord : Tendsto (fun t => mm_d_x t ω ()) atTop (𝓝 (l ())) :=
    ((continuous_apply ()).tendsto l).comp h
  have hdist : Tendsto (fun t => dist (mm_d_x t ω ()) (l ())) atTop
      (𝓝 0) := by
    have h := hcoord.dist (tendsto_const_nhds :
      Tendsto (fun _ => l ()) atTop (𝓝 (l ())))
    simpa using h
  have hev := hdist.eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hx : ∀ t, t ≠ 0 → mm_d_x t ω () = 1 ∨ mm_d_x t ω () = -1 := by
    intro t ht
    unfold mm_d_x
    by_cases h : ω t <;> simp [ht, h]
  have hM1 : 1 ≤ max N 1 := le_max_right _ _
  have hagree : ∀ t₁ t₂, max N 1 ≤ t₁ → max N 1 ≤ t₂ →
      mm_d_x t₁ ω () = mm_d_x t₂ ω () := by
    intro t₁ t₂ h₁ h₂
    have d1 := hN t₁ (le_trans (le_max_left _ _) h₁)
    have d2 := hN t₂ (le_trans (le_max_left _ _) h₂)
    have htri : dist (mm_d_x t₁ ω ()) (mm_d_x t₂ ω ()) < 1 := by
      have htr := dist_triangle (mm_d_x t₁ ω ()) (l ()) (mm_d_x t₂ ω ())
      rw [dist_comm (l ()) (mm_d_x t₂ ω ())] at htr
      have hadd := add_lt_add d1 d2
      norm_num at hadd
      exact lt_of_le_of_lt htr hadd
    have e1 := hx t₁ (by omega)
    have e2 := hx t₂ (by omega)
    rcases e1 with h1v | h1v <;> rcases e2 with h2v | h2v <;>
      rw [h1v, h2v] at htri ⊢ <;> rw [Real.dist_eq] at htri <;>
      norm_num at htri
  refine ⟨max N 1, ω (max N 1), fun t ht => ?_⟩
  have ht0 : t ≠ 0 := by omega
  have hM0 : max N 1 ≠ 0 := by omega
  have hag := hagree (max N 1) t le_rfl ht
  unfold mm_d_x at hag
  rw [ite_eq_right hM0, ite_eq_right ht0] at hag
  by_cases hM : ω (max N 1) <;> by_cases ht : ω t <;>
    simp [hM, ht] at hag ⊢ <;> norm_num at hag

private theorem mm_db_ae_not_tendsto :
    ∀ᵐ ω ∂mm_d_mu, ¬∃ l, Tendsto (fun t => mm_d_x t ω) atTop (𝓝 l) := by
  have hmem : {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b}ᶜ ∈
      MeasureTheory.ae mm_d_mu := by
    rw [MeasureTheory.mem_ae_iff, compl_compl]
    exact mm_db_T_null
  have hall : ∀ᵐ ω ∂mm_d_mu,
      ω ∉ {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} :=
    Filter.eventually_mem_set.mpr hmem
  refine hall.mono fun ω hω hex => hω ?_
  obtain ⟨l, hl⟩ := hex
  exact mm_db_conv_imp_mem ω l hl

/-- **Square-summable steps cannot be dropped** (boundary example; not in the source). On the
space of coin sequences `ℕ → Bool` there are a probability measure, a filtration and a model on
one coordinate (the zero map, steps `1`, no delays, noise `±1`) such that the update holds,
every delayed index tends to infinity, the measurability conditions of Assumption 2(a)-(c) hold,
the noise satisfies `IsCenteredNoise` with the envelope `1 + 0 * M₁(t) ^ 2`, the steps lie in
`[0, 1]` and have divergent sums, the zero map satisfies Assumption 4 with fixed point `0`, and
the iterates are bounded, while no deterministic constant bounds the squared-step partial sums
almost surely (Assumption 3(b) fails); the iterates converge to `0` on no path, and almost surely
they have no limit. The proof's witness is the fair-coin product measure with the filtration of
the first coordinates and the noise `±1` read from the next coordinate. -/
theorem exists_isAsyncIteration_bounded_not_tendsto :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (F : (Unit → ℝ) → Unit → ℝ) (α w : Unit → ℕ → (ℕ → Bool) → ℝ)
      (τ : Unit → Unit → ℕ → (ℕ → Bool) → ℕ) (x : ℕ → (ℕ → Bool) → Unit → ℝ),
      IsProbabilityMeasure μ ∧ IsAsyncIteration F α w τ x ∧ (∀ i j t ω, τ i j t ω ≤ t) ∧
      (∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop) ∧
      StronglyMeasurable[ℱ 0] (x 0) ∧ (∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t)) ∧
      (∀ i, StronglyAdapted ℱ (α i)) ∧ (∀ i j t, Measurable[ℱ t] (τ i j t)) ∧
      (∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
        fun ω => 1 + 0 * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop) ∧
      (¬∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C) ∧
      Monotone F ∧ Continuous F ∧ F 0 = 0 ∧ (∀ y, F y = y → y = 0) ∧
      (∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
        F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
        F (fun i => y i + r) ≤ fun i => F y i + r) ∧
      (∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) ∧
      (∀ ω, ¬Tendsto (fun t => x t ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, ¬∃ l, Tendsto (fun t => x t ω) atTop (𝓝 l) := by
  refine ⟨mm_d_mu, MeasureTheory.Filtration.piLE, mm_d_F, mm_d_alpha, mm_d_w,
    mm_d_tau, mm_d_x, mm_db_prob, mm_d_iter, mm_d_tau_le,
    Eventually.of_forall fun ω i j => mm_d_tau_tendsto i j ω,
    mm_d_x0_meas _, fun i t => mm_db_w_meas i t,
    fun i => mm_d_alpha_adapted _ i, fun i j t => mm_d_tau_meas _ i j t,
    fun i t => mm_db_centered i t,
    Eventually.of_forall fun ω i t => mm_d_alpha_mem i t ω,
    Eventually.of_forall fun ω i => mm_d_alpha_div i ω, mm_db_nosq,
    mm_d_F_mono, mm_d_F_cont, mm_d_F_fix, mm_d_F_uniq, mm_d_F_4d,
    Eventually.of_forall fun ω => ⟨1, fun t i => mm_d_bounded t ω i⟩,
    mm_d_not_tendsto_zero, mm_db_ae_not_tendsto⟩

end Boundary

end Cslib.MachineLearning.StochasticApproximation.MonotoneMap
