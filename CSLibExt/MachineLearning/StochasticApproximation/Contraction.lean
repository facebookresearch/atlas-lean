/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Boundedness

/-!
# Convergence of asynchronous stochastic approximation under a weighted contraction

Tsitsiklis (1994), Theorem 3 (p. 189) and its proof (Section 6, pp. 195-196): for the
asynchronous update with nonfuture reads, Assumption 1 (every delayed index `τ i j t` tends to
infinity), Assumption 2 (measurability, and the noise contract `IsCenteredNoise` with the
envelope `A + B * M₁(t) ^ 2`), steps in `[0, 1]`, Assumption 3 and Assumption 5 (positive
weights `v`, `0 ≤ β < 1` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`), the iterates
converge to `xstar` almost surely. As in `ae_bounded_of_growth`, the iteration map is assumed
Borel measurable. Assumption 5 bounds only distances to `xstar`, and `xstar` is then the unique
fixed point of `F` (`apply_eq_of_contraction`, `eq_of_apply_eq_of_contraction`).

The proof follows the source. Assumption 5 gives the growth bound (9) of Assumption 6
(`weightedMaxNorm_apply_le_of_contraction`), so Theorem 1 bounds the iterates almost surely. On
bounded paths the noise envelope is bounded, and Lemmas 1 and 2 give one restart threshold for
all coordinates (`ae_uniform_tail_restart_of_bounded`). Along such a path, Lemma 8
(`abs_sub_sub_restart_le`) keeps each coordinate near `xstar` plus the restarted noise, and the
box-shrinking step (`box_shrink`) turns a late bound `D` on `‖x(t) - xstar‖_v` into the bound
`β (1 + 2ε) D` (`tendsto_of_contraction_of_restart_tail`).

The source takes `xstar = 0` and unit weights without loss of generality; the statements here
keep a general `xstar` and general positive weights. The last comparison of the source's proof,
`β (1 + ε) D < β (1 + 2ε) D`, needs `β > 0`; the proof works with `max β (1 / 2)`, which also
satisfies Assumption 5.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
* T. Jaakkola, M. I. Jordan and S. P. Singh, *On the convergence of stochastic iterative dynamic
  programming algorithms*, MIT A.I. Memo No. 1441 (1993), Theorem 1: a related theorem for a
  weighted maximum-norm contraction, with separate gains for the iterate and the noise, no
  delays and almost surely finite square sums of the gains. It is a topic reference, not the
  statement formalized here.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Boundedness

namespace Cslib.MachineLearning.StochasticApproximation.Contraction

variable {Ω ι : Type*}

section Map

/-- **The center of Assumption 5 is a fixed point.** For finitely many coordinates and positive
weights `v`, if `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y` (Tsitsiklis 1994,
Assumption 5, eq. (8)), then `F xstar = xstar`, for any real `β`. -/
theorem apply_eq_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ}
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar)) :
    F xstar = xstar := by
  have h0 : weightedMaxNorm v (0 : ι → ℝ) = 0 := by
    apply le_antisymm
    · apply weightedMaxNorm_le hv le_rfl
      intro i
      simp
    · exact weightedMaxNorm_nonneg hv 0
  have h := hF xstar
  rw [sub_self, h0, mul_zero] at h
  have hnorm : weightedMaxNorm v (F xstar - xstar) = 0 :=
    le_antisymm h (weightedMaxNorm_nonneg hv _)
  funext i
  have hci := abs_le_mul_weightedMaxNorm hv (F xstar - xstar) i
  rw [hnorm, mul_zero] at hci
  simp only [Pi.sub_apply] at hci
  have h2 : |F xstar i - xstar i| = 0 := le_antisymm hci (abs_nonneg _)
  have h3 : F xstar i - xstar i = 0 := abs_eq_zero.mp h2
  exact sub_eq_zero.mp h3

/-- **The fixed point is unique.** For finitely many coordinates, positive weights `v` and
`β < 1`, if `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y` (Tsitsiklis 1994, Assumption 5),
then every `y` with `F y = y` equals `xstar`. -/
theorem eq_of_apply_eq_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ} (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {y : ι → ℝ} (hy : F y = y) : y = xstar := by
  have h := hF y
  rw [hy] at h
  have hnn := weightedMaxNorm_nonneg hv (y - xstar)
  have hnorm : weightedMaxNorm v (y - xstar) = 0 := by
    by_contra hne
    have hpos : 0 < weightedMaxNorm v (y - xstar) := lt_of_le_of_ne hnn (Ne.symm hne)
    have hmul := mul_pos hpos (sub_pos.mpr hβ1)
    nlinarith [h, hmul]
  funext i
  have hci := abs_le_mul_weightedMaxNorm hv (y - xstar) i
  rw [hnorm, mul_zero] at hci
  simp only [Pi.sub_apply] at hci
  have h2 : |y i - xstar i| = 0 := le_antisymm hci (abs_nonneg _)
  have h3 : y i - xstar i = 0 := abs_eq_zero.mp h2
  exact sub_eq_zero.mp h3

/-- **Assumption 5 gives the growth bound (9)** (Tsitsiklis 1994, proof of Theorem 3, p. 195,
where Theorem 1 is applied). For finitely many coordinates, positive weights `v` and `β ≥ 0`, if
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`, then
`‖F y‖_v ≤ β ‖y‖_v + (1 + β) ‖xstar‖_v` for every `y`: Assumption 6 with the same `v` and `β`
and `D = (1 + β) ‖xstar‖_v`. -/
theorem weightedMaxNorm_apply_le_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    (y : ι → ℝ) :
    weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + (1 + β) * weightedMaxNorm v xstar := by
  have hNy : 0 ≤ weightedMaxNorm v y := weightedMaxNorm_nonneg hv y
  have hNx : 0 ≤ weightedMaxNorm v xstar := weightedMaxNorm_nonneg hv xstar
  have hr : 0 ≤ β * weightedMaxNorm v y + (1 + β) * weightedMaxNorm v xstar :=
    add_nonneg (mul_nonneg hβ hNy) (mul_nonneg (by linarith) hNx)
  have hdiff : weightedMaxNorm v (y - xstar) ≤
      weightedMaxNorm v y + weightedMaxNorm v xstar := by
    apply weightedMaxNorm_le hv (add_nonneg hNy hNx)
    intro j
    have htri : |y j - xstar j| ≤ |y j| + |xstar j| := by
      calc |y j - xstar j| = |y j + -xstar j| := by rw [sub_eq_add_neg]
        _ ≤ |y j| + |-xstar j| := abs_add_le _ _
        _ = |y j| + |xstar j| := by rw [abs_neg]
    have hyj := abs_le_mul_weightedMaxNorm hv y j
    have hxj := abs_le_mul_weightedMaxNorm hv xstar j
    simp only [Pi.sub_apply]
    linarith [htri, hyj, hxj]
  apply weightedMaxNorm_le hv hr
  intro i
  have htri1 : |F y i| ≤ |F y i - xstar i| + |xstar i| := by
    calc |F y i| = |(F y i - xstar i) + xstar i| := by congr 1; ring
      _ ≤ |F y i - xstar i| + |xstar i| := abs_add_le _ _
  have hFy := abs_le_mul_weightedMaxNorm hv (F y - xstar) i
  simp only [Pi.sub_apply] at hFy
  have hxs := abs_le_mul_weightedMaxNorm hv xstar i
  have hcon2 : weightedMaxNorm v (F y - xstar) ≤
      β * (weightedMaxNorm v y + weightedMaxNorm v xstar) :=
    le_trans (hF y) (mul_le_mul_of_nonneg_left hdiff hβ)
  have hFy2 : v i * weightedMaxNorm v (F y - xstar) ≤
      v i * (β * (weightedMaxNorm v y + weightedMaxNorm v xstar)) :=
    mul_le_mul_of_nonneg_left hcon2 (le_of_lt (hv i))
  have hstep : |F y i - xstar i| + |xstar i| ≤
      v i * (β * (weightedMaxNorm v y + weightedMaxNorm v xstar)) +
        v i * weightedMaxNorm v xstar :=
    add_le_add (le_trans hFy hFy2) hxs
  have hfin := le_trans htri1 hstep
  have heq : v i * (β * (weightedMaxNorm v y + weightedMaxNorm v xstar)) +
      v i * weightedMaxNorm v xstar =
      v i * (β * weightedMaxNorm v y + (1 + β) * weightedMaxNorm v xstar) := by ring
  rw [heq] at hfin
  exact hfin

end Map

section Pathwise

/-- **Products of `1 - a` vanish** (Tsitsiklis 1994, p. 195: Assumption 3(a) makes the infinite
product of `1 - α_i(τ)` vanish). If `a t ∈ [0, 1]` for every `t` and the partial sums of `a`
tend to infinity, then for every start `t₀` the products `∏ s < n, (1 - a (t₀ + s))` tend
to `0`. -/
theorem tendsto_prod_one_sub_of_tendsto_sum {a : ℕ → ℝ} (ha : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop) (t₀ : ℕ) :
    Tendsto (fun n => ∏ s ∈ Finset.range n, (1 - a (t₀ + s))) atTop (𝓝 0) := by
  have ha01 : ∀ t, 0 ≤ 1 - a (t₀ + t) := by
    intro t
    have h := Set.mem_Icc.mp (ha (t₀ + t))
    linarith
  have hexp : ∀ t, 1 - a (t₀ + t) ≤ Real.exp (-a (t₀ + t)) := by
    intro t
    have h := Real.add_one_le_exp (-a (t₀ + t))
    linarith
  have hcomp : Tendsto (fun n => ∑ t ∈ Finset.range (t₀ + n), a t) atTop atTop := by
    have h : Tendsto (fun n => ∑ t ∈ Finset.range (n + t₀), a t) atTop atTop :=
      (tendsto_add_atTop_iff_nat t₀).mpr hdiv
    have heq : (fun n => ∑ t ∈ Finset.range (n + t₀), a t) =
        (fun n => ∑ t ∈ Finset.range (t₀ + n), a t) := by
      funext n
      show ∑ t ∈ Finset.range (n + t₀), a t = ∑ t ∈ Finset.range (t₀ + n), a t
      rw [add_comm n t₀]
    rwa [heq] at h
  have hshift : Tendsto (fun n => ∑ s ∈ Finset.range n, a (t₀ + s)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hb := tendsto_atTop.mp hcomp (b + ∑ t ∈ Finset.range t₀, a t)
    filter_upwards [hb] with n hn
    have hsplit := Finset.sum_range_add a t₀ n
    linarith
  have hneg : Tendsto (fun n => -∑ s ∈ Finset.range n, a (t₀ + s)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    have hb := tendsto_atTop.mp hshift (-b)
    filter_upwards [hb] with n hn
    linarith
  have hexp0 : Tendsto (fun n => Real.exp (-∑ s ∈ Finset.range n, a (t₀ + s)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0 ?_ ?_
  · intro n
    exact Finset.prod_nonneg (fun s _ => ha01 s)
  · intro n
    have hprod : ∀ m, ∏ s ∈ Finset.range m, (1 - a (t₀ + s)) ≤
        ∏ s ∈ Finset.range m, Real.exp (-a (t₀ + s)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih (hexp m) (ha01 m) ?_
        exact Finset.prod_nonneg fun s _ => Real.exp_nonneg _
    have hexpsum : ∏ s ∈ Finset.range n, Real.exp (-a (t₀ + s)) =
        Real.exp (-∑ s ∈ Finset.range n, a (t₀ + s)) := by
      rw [← Real.exp_sum]
      congr 1
      exact Finset.sum_neg_distrib _
    exact (hprod n).trans_eq hexpsum

/-- **Lemma 8** (Tsitsiklis 1994, p. 196, eq. (25)), centered at `xstar` and with weights `v`.
For finitely many coordinates, let `x` follow the asynchronous update, with positive weights
`v`, `β ≥ 0` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`, and with steps in `[0, 1]`
along the path `ω`. If `‖x(t₀) - xstar‖_v ≤ D` and every state read at a time `t₀ + n` lies
within `D` of `xstar` in `‖·‖_v`, then at every time `t₀ + n` each coordinate differs from
`xstar i` plus the noise restarted at `t₀` by at most `v i * Y(n)`, where
`Y(n) = β D + (1 - β) D ∏ s < n, (1 - α i (t₀ + s))` solves the recursion (24) from
`Y(0) = D`. -/
theorem abs_sub_sub_restart_le [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β D : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    (h0 : weightedMaxNorm v (x t₀ ω - xstar) ≤ D)
    (hdel : ∀ i n, weightedMaxNorm v (delayedState x τ i (t₀ + n) ω - xstar) ≤ D)
    (i : ι) (n : ℕ) :
    |x (t₀ + n) ω i - xstar i - restart (α i) (w i) t₀ n ω| ≤
      v i * (β * D + (1 - β) * D * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω)) := by
    induction n with
    | zero =>
      have hR0 : restart (α i) (w i) t₀ 0 ω = 0 := rfl
      have hvi : 0 ≤ v i := le_of_lt (hv i)
      have habs :=
        abs_le_mul_weightedMaxNorm hv (x t₀ ω - xstar) i
      have hle1 : |x t₀ ω i - xstar i| ≤ v i * D := by
        calc |x t₀ ω i - xstar i|
            = |(x t₀ ω - xstar) i| := rfl
          _ ≤ v i * weightedMaxNorm v (x t₀ ω - xstar) :=
            habs
          _ ≤ v i * D := mul_le_mul_of_nonneg_left h0 hvi
      have hprod :
          ∏ s ∈ Finset.range 0, (1 - α i (t₀ + s) ω) = 1 := by
        simp
      have heq :
          v i * (β * D + (1 - β) * D *
            ∏ s ∈ Finset.range 0, (1 - α i (t₀ + s) ω)) =
            v i * D := by
        rw [hprod]
        ring
      rw [heq]
      simpa [hR0] using hle1
    | succ n ih =>
      have hvi : 0 ≤ v i := le_of_lt (hv i)
      have ha_mem := hα i (t₀ + n)
      have ha0 : 0 ≤ α i (t₀ + n) ω := ha_mem.1
      have h1a : 0 ≤ 1 - α i (t₀ + n) ω := by
        have hle := ha_mem.2
        linarith
      have ht : t₀ + (n + 1) = (t₀ + n) + 1 := by omega
      have hx_eq := hx (t₀ + n) ω i
      have hR_eq :
          restart (α i) (w i) t₀ (n + 1) ω =
            (1 - α i (t₀ + n) ω) *
              restart (α i) (w i) t₀ n ω +
              α i (t₀ + n) ω * w i (t₀ + n) ω := rfl
      have he :
          x (t₀ + (n + 1)) ω i - xstar i -
              restart (α i) (w i) t₀ (n + 1) ω =
            (1 - α i (t₀ + n) ω) *
              (x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω) +
              α i (t₀ + n) ω *
                (F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i) := by
        rw [ht, hx_eq, hR_eq]
        ring
      have hFabs :=
        abs_le_mul_weightedMaxNorm hv
          (F (delayedState x τ i (t₀ + n) ω) - xstar) i
      have hFle := hF (delayedState x τ i (t₀ + n) ω)
      have hdel_le := hdel i n
      have hβD :
          β * weightedMaxNorm v
              (delayedState x τ i (t₀ + n) ω - xstar) ≤
            β * D :=
        mul_le_mul_of_nonneg_left hdel_le hβ
      have hFb :
          |F (delayedState x τ i (t₀ + n) ω) i - xstar i| ≤
            v i * (β * D) := by
        calc |F (delayedState x τ i (t₀ + n) ω) i - xstar i|
            = |(F (delayedState x τ i (t₀ + n) ω) - xstar) i| :=
              rfl
          _ ≤ v i * weightedMaxNorm v
              (F (delayedState x τ i (t₀ + n) ω) - xstar) :=
              hFabs
          _ ≤ v i * (β * weightedMaxNorm v
              (delayedState x τ i (t₀ + n) ω - xstar)) :=
              mul_le_mul_of_nonneg_left hFle hvi
          _ ≤ v i * (β * D) :=
              mul_le_mul_of_nonneg_left hβD hvi
      have htri :
          |x (t₀ + (n + 1)) ω i - xstar i -
              restart (α i) (w i) t₀ (n + 1) ω| ≤
            (1 - α i (t₀ + n) ω) *
              |x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω| +
              α i (t₀ + n) ω *
                |F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i| := by
        rw [he]
        calc |(1 - α i (t₀ + n) ω) *
              (x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω) +
              α i (t₀ + n) ω *
                (F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i)|
            ≤ |(1 - α i (t₀ + n) ω) *
                (x (t₀ + n) ω i - xstar i -
                  restart (α i) (w i) t₀ n ω)| +
                |α i (t₀ + n) ω *
                  (F (delayedState x τ i (t₀ + n) ω) i -
                    xstar i)| :=
              abs_add_le _ _
          _ = (1 - α i (t₀ + n) ω) *
              |x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω| +
              α i (t₀ + n) ω *
                |F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1a,
                abs_of_nonneg ha0]
      have hcomb :
          (1 - α i (t₀ + n) ω) *
              |x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω| +
              α i (t₀ + n) ω *
                |F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i| ≤
            (1 - α i (t₀ + n) ω) *
              (v i * (β * D + (1 - β) * D *
                ∏ s ∈ Finset.range n,
                  (1 - α i (t₀ + s) ω))) +
              α i (t₀ + n) ω * (v i * (β * D)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left ih h1a
        · exact mul_le_mul_of_nonneg_left hFb ha0
      have hprod :
          ∏ s ∈ Finset.range (n + 1),
              (1 - α i (t₀ + s) ω) =
            (∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω)) *
              (1 - α i (t₀ + n) ω) :=
        Finset.prod_range_succ _ _
      have hY :
          (1 - α i (t₀ + n) ω) *
              (β * D + (1 - β) * D *
                ∏ s ∈ Finset.range n,
                  (1 - α i (t₀ + s) ω)) +
              α i (t₀ + n) ω * (β * D) =
            β * D + (1 - β) * D *
              ∏ s ∈ Finset.range (n + 1),
                (1 - α i (t₀ + s) ω) := by
        rw [hprod]
        ring
      calc |x (t₀ + (n + 1)) ω i - xstar i -
            restart (α i) (w i) t₀ (n + 1) ω|
          ≤ (1 - α i (t₀ + n) ω) *
              |x (t₀ + n) ω i - xstar i -
                restart (α i) (w i) t₀ n ω| +
              α i (t₀ + n) ω *
                |F (delayedState x τ i (t₀ + n) ω) i -
                  xstar i| := htri
        _ ≤ (1 - α i (t₀ + n) ω) *
              (v i * (β * D + (1 - β) * D *
                ∏ s ∈ Finset.range n,
                  (1 - α i (t₀ + s) ω))) +
              α i (t₀ + n) ω * (v i * (β * D)) := hcomb
        _ = v i * (β * D + (1 - β) * D *
              ∏ s ∈ Finset.range (n + 1),
                (1 - α i (t₀ + s) ω)) := by
          rw [← hY]
          ring

/-- **Box-shrinking step** (Tsitsiklis 1994, proof of Theorem 3, pp. 195-196). For finitely many
coordinates, let `x` follow the asynchronous update, with positive weights `v`, `β > 0` and
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`. Along a path `ω` on which the steps lie in
`[0, 1]` and have divergent sums, every delayed index `τ i j t` tends to infinity
(Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays within
`δ` of `0` in every coordinate, let `ε > 0`, `D > 0` and `‖x(t) - xstar‖_v ≤ D` for every
`t ≥ T`. Then `‖x(t) - xstar‖_v ≤ β (1 + 2ε) D` for every late enough `t`. -/
theorem box_shrink [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β ε D : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ : 0 < β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hε : 0 < ε) (hD : 0 < D) {T : ℕ}
    (hT : ∀ t ≥ T, weightedMaxNorm v (x t ω - xstar) ≤ D) :
    ∃ T', ∀ t ≥ T', weightedMaxNorm v (x t ω - xstar) ≤ β * (1 + 2 * ε) * D := by
    have hβ0 : 0 ≤ β := le_of_lt hβ
    have hεβD : 0 < ε * β * D :=
      mul_pos (mul_pos hε hβ) hD
    have h1ε : 0 < (1 : ℝ) + 2 * ε := by linarith
    have htarget_nonneg : 0 ≤ β * (1 + 2 * ε) * D :=
      le_of_lt (mul_pos (mul_pos hβ h1ε) hD)
    have hnoise_ex : ∀ i, ∃ Tn, ∀ t₀ ≥ Tn, ∀ n,
        |restart (α i) (w i) t₀ n ω| ≤
          v i * (ε * β * D) := by
      intro i
      have hδ : 0 < v i * (ε * β * D) :=
        mul_pos (hv i) hεβD
      obtain ⟨Tn, hTn⟩ := hW _ hδ
      exact ⟨Tn, fun t₀ ht₀ n => hTn i t₀ ht₀ n⟩
    have hnoise_ev : ∀ᶠ t₀ in Filter.atTop, ∀ i n,
        |restart (α i) (w i) t₀ n ω| ≤
          v i * (ε * β * D) := by
      have hall : ∀ i, ∀ᶠ t₀ in Filter.atTop, ∀ n,
          |restart (α i) (w i) t₀ n ω| ≤
            v i * (ε * β * D) := by
        intro i
        obtain ⟨Tn, hTn⟩ := hnoise_ex i
        exact Filter.eventually_atTop.mpr
          ⟨Tn, fun t₀ ht₀ n => hTn t₀ ht₀ n⟩
      exact Filter.eventually_all.mpr hall
    obtain ⟨Tnoise, hTnoise⟩ :=
      Filter.eventually_atTop.mp hnoise_ev
    have hτ_ev : ∀ᶠ t in Filter.atTop, ∀ i j,
        T ≤ τ i j t ω := by
      have hall : ∀ i, ∀ᶠ t in Filter.atTop, ∀ j,
          T ≤ τ i j t ω := by
        intro i
        exact Filter.eventually_all.mpr fun j =>
          (hτ_lim i j).eventually
            (Filter.eventually_ge_atTop T)
      exact Filter.eventually_all.mpr hall
    obtain ⟨Tdelay, hTdelay⟩ :=
      Filter.eventually_atTop.mp hτ_ev
    set t₀ := max (max Tnoise Tdelay) T with ht₀_def
    have ht_noise : Tnoise ≤ t₀ := by
      rw [ht₀_def]
      exact le_trans (le_max_left Tnoise Tdelay)
        (le_max_left (max Tnoise Tdelay) T)
    have ht_delay : Tdelay ≤ t₀ := by
      rw [ht₀_def]
      exact le_trans (le_max_right Tnoise Tdelay)
        (le_max_left (max Tnoise Tdelay) T)
    have ht_T : T ≤ t₀ := by
      rw [ht₀_def]
      exact le_max_right (max Tnoise Tdelay) T
    have h0 : weightedMaxNorm v (x t₀ ω - xstar) ≤ D :=
      hT t₀ ht_T
    have hdel : ∀ i n, weightedMaxNorm v
        (delayedState x τ i (t₀ + n) ω - xstar) ≤ D := by
      intro i n
      apply weightedMaxNorm_le hv (le_of_lt hD)
      intro j
      have htn_ge : Tdelay ≤ t₀ + n := by omega
      have hs_ge : T ≤ τ i j (t₀ + n) ω :=
        hTdelay (t₀ + n) htn_ge i j
      have hTs := hT _ hs_ge
      have habs := abs_le_mul_weightedMaxNorm hv
        (x (τ i j (t₀ + n) ω) ω - xstar) j
      have hle : |x (τ i j (t₀ + n) ω) ω j - xstar j| ≤
          v j * D := by
        calc |x (τ i j (t₀ + n) ω) ω j - xstar j|
            = |(x (τ i j (t₀ + n) ω) ω - xstar) j| := rfl
          _ ≤ v j * weightedMaxNorm v
              (x (τ i j (t₀ + n) ω) ω - xstar) := habs
          _ ≤ v j * D :=
              mul_le_mul_of_nonneg_left hTs
                (le_of_lt (hv j))
      have heq : (delayedState x τ i (t₀ + n) ω - xstar) j =
          x (τ i j (t₀ + n) ω) ω j - xstar j := rfl
      rw [heq]
      exact hle
    by_cases hβ1 : β < 1
    · have h1β : 0 < (1 : ℝ) - β := by linarith
      have hthresh : 0 < ε * β := mul_pos hε hβ
      have hprod_ev : ∀ᶠ n in Filter.atTop, ∀ i,
          ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) ≤
            ε * β := by
        have hall : ∀ i, ∀ᶠ n in Filter.atTop,
            ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) ≤
              ε * β := by
          intro i
          have hPtend :=
            tendsto_prod_one_sub_of_tendsto_sum (hα i)
              (hα_div i) t₀
          have hmem : Set.Iio (ε * β) ∈ 𝓝 (0 : ℝ) :=
            Iio_mem_nhds hthresh
          have hevIio : ∀ᶠ y in 𝓝 (0 : ℝ),
              y ∈ Set.Iio (ε * β) :=
            Filter.eventually_mem_set.mpr hmem
          have hev := hPtend.eventually hevIio
          exact hev.mono fun n hn =>
            le_of_lt (Set.mem_Iio.mp hn)
        exact Filter.eventually_all.mpr hall
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hprod_ev
      refine ⟨t₀ + N, fun t ht => ?_⟩
      have ht₀t : t₀ ≤ t := by omega
      have hn_eq : t₀ + (t - t₀) = t := by omega
      have hn_ge : N ≤ t - t₀ := by omega
      apply weightedMaxNorm_le hv htarget_nonneg
      intro i
      have hLem : |x (t₀ + (t - t₀)) ω i - xstar i -
          restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (β * D + (1 - β) * D *
            ∏ s ∈ Finset.range (t - t₀),
              (1 - α i (t₀ + s) ω)) :=
        abs_sub_sub_restart_le hx hv hβ0 hF hα h0 hdel i
          (t - t₀)
      rw [hn_eq] at hLem
      have hRle : |restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (ε * β * D) :=
        hTnoise t₀ ht_noise i (t - t₀)
      have hPle : ∏ s ∈ Finset.range (t - t₀),
          (1 - α i (t₀ + s) ω) ≤ ε * β :=
        hN (t - t₀) hn_ge i
      have h1βD_nonneg : 0 ≤ (1 - β) * D :=
        le_of_lt (mul_pos h1β hD)
      have hmul : (1 - β) * D *
          ∏ s ∈ Finset.range (t - t₀),
            (1 - α i (t₀ + s) ω) ≤
          (1 - β) * D * (ε * β) :=
        mul_le_mul_of_nonneg_left hPle h1βD_nonneg
      have hDεβ_nonneg : 0 ≤ D * (ε * β) :=
        le_of_lt (mul_pos hD (mul_pos hε hβ))
      have h1β_le1 : (1 : ℝ) - β ≤ 1 := by linarith
      have hbase : (1 - β) * (D * (ε * β)) ≤
          1 * (D * (ε * β)) :=
        mul_le_mul_of_nonneg_right h1β_le1 hDεβ_nonneg
      have hLHS : (1 - β) * D * (ε * β) =
          (1 - β) * (D * (ε * β)) := by ring
      have hRHS : ε * β * D = 1 * (D * (ε * β)) := by
        ring
      have hle2 : (1 - β) * D * (ε * β) ≤ ε * β * D := by
        rw [hLHS, hRHS]
        exact hbase
      have hYle : β * D + (1 - β) * D *
          ∏ s ∈ Finset.range (t - t₀),
            (1 - α i (t₀ + s) ω) ≤
          β * D + ε * β * D :=
        add_le_add_right (le_trans hmul hle2) _
      have hvi : 0 ≤ v i := le_of_lt (hv i)
      have hsplit : |x t ω i - xstar i| ≤
          |x t ω i - xstar i -
            restart (α i) (w i) t₀ (t - t₀) ω| +
            |restart (α i) (w i) t₀ (t - t₀) ω| := by
        calc |x t ω i - xstar i|
            = |(x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω) +
                restart (α i) (w i) t₀ (t - t₀) ω| := by
              congr 1
              ring
          _ ≤ |x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω| +
                |restart (α i) (w i) t₀ (t - t₀) ω| :=
              abs_add_le _ _
      have hsum : |x t ω i - xstar i -
          restart (α i) (w i) t₀ (t - t₀) ω| +
          |restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (β * D + ε * β * D) +
            v i * (ε * β * D) := by
        apply add_le_add
        · exact le_trans hLem
            (mul_le_mul_of_nonneg_left hYle hvi)
        · exact hRle
      have hfinal : v i * (β * D + ε * β * D) +
          v i * (ε * β * D) =
          v i * (β * (1 + 2 * ε) * D) := by ring
      have hgoal : |x t ω i - xstar i| ≤
          v i * (β * (1 + 2 * ε) * D) := by
        calc |x t ω i - xstar i|
            ≤ |x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω| +
                |restart (α i) (w i) t₀ (t - t₀) ω| :=
              hsplit
          _ ≤ v i * (β * D + ε * β * D) +
              v i * (ε * β * D) := hsum
          _ = v i * (β * (1 + 2 * ε) * D) := hfinal
      simpa using hgoal
    · have hβ1 : 1 ≤ β := le_of_not_gt hβ1
      refine ⟨t₀, fun t ht => ?_⟩
      have ht₀t : t₀ ≤ t := by omega
      have hn_eq : t₀ + (t - t₀) = t := by omega
      apply weightedMaxNorm_le hv htarget_nonneg
      intro i
      have hLem : |x (t₀ + (t - t₀)) ω i - xstar i -
          restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (β * D + (1 - β) * D *
            ∏ s ∈ Finset.range (t - t₀),
              (1 - α i (t₀ + s) ω)) :=
        abs_sub_sub_restart_le hx hv hβ0 hF hα h0 hdel i
          (t - t₀)
      rw [hn_eq] at hLem
      have hRle : |restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (ε * β * D) :=
        hTnoise t₀ ht_noise i (t - t₀)
      have hPnonneg : 0 ≤ ∏ s ∈ Finset.range (t - t₀),
          (1 - α i (t₀ + s) ω) := by
        apply Finset.prod_nonneg
        intro s hs
        have hle := (hα i (t₀ + s)).2
        linarith
      have h1β_le : (1 : ℝ) - β ≤ 0 := by linarith
      have h1βD_le : (1 - β) * D ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1β_le (le_of_lt hD)
      have hYP_le : (1 - β) * D *
          ∏ s ∈ Finset.range (t - t₀),
            (1 - α i (t₀ + s) ω) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_right h1βD_le hPnonneg
        simpa using h
      have hYle : β * D + (1 - β) * D *
          ∏ s ∈ Finset.range (t - t₀),
            (1 - α i (t₀ + s) ω) ≤
          β * D + ε * β * D := by
        apply add_le_add_right
        exact le_trans hYP_le (le_of_lt hεβD)
      have hvi : 0 ≤ v i := le_of_lt (hv i)
      have hsplit : |x t ω i - xstar i| ≤
          |x t ω i - xstar i -
            restart (α i) (w i) t₀ (t - t₀) ω| +
            |restart (α i) (w i) t₀ (t - t₀) ω| := by
        calc |x t ω i - xstar i|
            = |(x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω) +
                restart (α i) (w i) t₀ (t - t₀) ω| := by
              congr 1
              ring
          _ ≤ |x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω| +
                |restart (α i) (w i) t₀ (t - t₀) ω| :=
              abs_add_le _ _
      have hsum : |x t ω i - xstar i -
          restart (α i) (w i) t₀ (t - t₀) ω| +
          |restart (α i) (w i) t₀ (t - t₀) ω| ≤
          v i * (β * D + ε * β * D) +
            v i * (ε * β * D) := by
        apply add_le_add
        · exact le_trans hLem
            (mul_le_mul_of_nonneg_left hYle hvi)
        · exact hRle
      have hfinal : v i * (β * D + ε * β * D) +
          v i * (ε * β * D) =
          v i * (β * (1 + 2 * ε) * D) := by ring
      have hgoal : |x t ω i - xstar i| ≤
          v i * (β * (1 + 2 * ε) * D) := by
        calc |x t ω i - xstar i|
            ≤ |x t ω i - xstar i -
                restart (α i) (w i) t₀ (t - t₀) ω| +
                |restart (α i) (w i) t₀ (t - t₀) ω| :=
              hsplit
          _ ≤ v i * (β * D + ε * β * D) +
              v i * (ε * β * D) := hsum
          _ = v i * (β * (1 + 2 * ε) * D) := hfinal
      simpa using hgoal

/-- **Theorem 3 along one path** (Tsitsiklis 1994, proof of Theorem 3, pp. 195-196). For finitely
many coordinates, let `x` follow the asynchronous update, with positive weights `v`, `β < 1` and
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`. Along a path `ω` on which the steps lie in
`[0, 1]` and have divergent sums, every delayed index tends to infinity, for every `δ > 0` the
noise restarted at any late enough time stays within `δ` of `0` in every coordinate, and the
iterates are bounded, `x(t)` converges to `xstar`. -/
theorem tendsto_of_contraction_of_restart_tail [Finite ι] {F : (ι → ℝ) → ι → ℝ}
    {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ}
    {β : ℝ} (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hbdd : ∃ K, ∀ t i, |x t ω i| ≤ K) :
    Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  set β' : ℝ := max β (1 / 2) with hβ'def
  have hβ'0 : 0 < β' := by
    rw [hβ'def]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) (le_max_right _ _)
  have hβ'1 : β' < 1 := by
    rw [hβ'def]
    exact max_lt hβ1 (show (1 / 2 : ℝ) < 1 by norm_num)
  have hF' : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β' * weightedMaxNorm v (y - xstar) := by
    intro y
    refine (hF y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact weightedMaxNorm_nonneg hv _
  set ε : ℝ := (1 - β') / (4 * β') with hεdef
  have hε : 0 < ε :=
    div_pos (sub_pos.mpr hβ'1) (mul_pos (show (0 : ℝ) < 4 by norm_num) hβ'0)
  have hβ'ne : β' ≠ 0 := ne_of_gt hβ'0
  have heq : β' * (1 + 2 * ε) = (1 + β') / 2 := by
    have h4 : (4 : ℝ) * β' ≠ 0 := mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) hβ'ne
    rw [hεdef]
    field_simp
    ring
  set q : ℝ := β' * (1 + 2 * ε) with hqdef
  have hq1 : q < 1 := by rw [heq]; linarith
  have hq0 : 0 ≤ q := by
    rw [hqdef]
    exact mul_nonneg hβ'0.le (by linarith)
  have hqpos : 0 < q := by
    rw [hqdef]
    exact mul_pos hβ'0 (by linarith)
  obtain ⟨K, hK⟩ := hbdd
  have hK' : ∀ t i, |x t ω i| ≤ |K| := fun t i => (hK t i).trans (le_abs_self K)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun i => (|K| + |xstar i|) / v i)
  have hM' : ∀ i, (|K| + |xstar i|) / v i ≤ M := fun i => hM (Set.mem_range_self i)
  set D₀ : ℝ := max M 0 + 1 with hD₀def
  have hD₀ : 0 < D₀ := by
    have h := le_max_right M 0
    linarith
  have hT₀ : ∀ t ≥ 0, weightedMaxNorm v (x t ω - xstar) ≤ D₀ := by
    intro t _
    refine weightedMaxNorm_le hv (le_of_lt hD₀) (fun i => ?_)
    rw [Pi.sub_apply]
    have h1 : |x t ω i - xstar i| ≤ |K| + |xstar i| :=
      calc |x t ω i - xstar i| ≤ |x t ω i| + |xstar i| := abs_sub _ _
        _ ≤ |K| + |xstar i| := add_le_add (hK' t i) le_rfl
    have h2 : |K| + |xstar i| = v i * ((|K| + |xstar i|) / v i) := by
      have h0 := ne_of_gt (hv i)
      field_simp
    have h3 : v i * ((|K| + |xstar i|) / v i) ≤ v i * D₀ := by
      apply mul_le_mul_of_nonneg_left _ (hv i).le
      have hm := hM' i
      have h := le_max_left M 0
      linarith
    calc |x t ω i - xstar i| ≤ |K| + |xstar i| := h1
      _ = v i * ((|K| + |xstar i|) / v i) := h2
      _ ≤ v i * D₀ := h3
  have hiter : ∀ n, ∃ T, ∀ t ≥ T, weightedMaxNorm v (x t ω - xstar) ≤ q ^ n * D₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, fun t _ => ?_⟩
      simpa using hT₀ t (Nat.zero_le t)
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      have hDpos : 0 < q ^ n * D₀ := mul_pos (pow_pos hqpos n) hD₀
      obtain ⟨T', hT'⟩ := box_shrink hx hv hβ'0 hF' hα hα_div hτ_lim hW hε hDpos hT
      refine ⟨T', fun t ht => ?_⟩
      have heq2 : β' * (1 + 2 * ε) * (q ^ n * D₀) = q ^ (n + 1) * D₀ := by
        rw [hqdef, pow_succ']
        ring
      calc weightedMaxNorm v (x t ω - xstar)
          ≤ β' * (1 + 2 * ε) * (q ^ n * D₀) := hT' t ht
        _ = q ^ (n + 1) * D₀ := heq2
  have hWN0 : Tendsto (fun t => weightedMaxNorm v (x t ω - xstar)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hqpow : Tendsto (fun n => q ^ n * D₀) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using h0.mul_const D₀
    have hev := hqpow.eventually (Iic_mem_nhds (half_pos hη))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have h2 : q ^ N * D₀ ≤ η / 2 := hN N le_rfl
    obtain ⟨T, hT⟩ := hiter N
    refine eventually_atTop.mpr ⟨T, fun t ht => ?_⟩
    have h1 := hT t ht
    have hnn : 0 ≤ weightedMaxNorm v (x t ω - xstar) := weightedMaxNorm_nonneg hv _
    rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  have hcoord : ∀ i, Tendsto (fun t => x t ω i) atTop (𝓝 (xstar i)) := by
    intro i
    have hgi : Tendsto (fun t => weightedMaxNorm v (x t ω - xstar) * v i) atTop (𝓝 0) := by
      simpa using hWN0.mul_const (v i)
    have hsub : Tendsto (fun t => x t ω i - xstar i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) hgi
      change ‖x t ω i - xstar i‖ ≤ weightedMaxNorm v (x t ω - xstar) * v i
      rw [Real.norm_eq_abs]
      have h := abs_le_mul_weightedMaxNorm hv (x t ω - xstar) i
      calc |x t ω i - xstar i| = |(x t ω - xstar) i| := by rw [Pi.sub_apply]
        _ ≤ v i * weightedMaxNorm v (x t ω - xstar) := h
        _ = weightedMaxNorm v (x t ω - xstar) * v i := mul_comm _ _
    simpa using hsub.add_const (xstar i)
  exact tendsto_pi_nhds.mpr hcoord

end Pathwise

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β A B C : ℝ}

/-- **Noise averaging on bounded paths** (Tsitsiklis 1994, proofs of Theorems 2 and 3: Lemma 1
for the processes (22) and (23), restarted as in Lemma 2). On a probability space with a
filtration `ℱ` indexed by `ℕ`, for finitely many coordinates, let the iterates be adapted, the
noise be `ℱ (t + 1)`-measurable and satisfy `IsCenteredNoise` with the envelope
`A + B * M₁(t) ^ 2`, and the steps be adapted, lie in `[0, 1]` and have divergent sums, with
every squared-step partial sum at most the deterministic `C`. If the iterates are bounded almost
surely, then almost surely, for every `δ > 0`, one time `T` serves all coordinates: the noise
restarted at any `t₀ ≥ T` stays within `δ` of `0` forever. -/
theorem ae_uniform_tail_restart_of_bounded (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ := by
  have hB_adapted : ∀ (i : ι), StronglyAdapted ℱ (fun t ω =>
      A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) := by
    intro i t
    have hR : StronglyMeasurable[ℱ t] fun ω =>
        runMax (fun _ => 1) (fun s => x s ω) t :=
      stronglyAdapted_runMax hx_adapted (fun _ => 1) t
    have hsq : StronglyMeasurable[ℱ t] fun ω =>
        runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
      have h := hR.mul hR
      have heq : (fun ω => runMax (fun _ => 1) (fun s => x s ω) t ^ 2) =
          (fun ω => runMax (fun _ => 1) (fun s => x s ω) t) *
            (fun ω => runMax (fun _ => 1) (fun s => x s ω) t) := by
        funext ω
        simp [pow_two, Pi.mul_apply]
      rw [heq]
      exact h
    have hBc : StronglyMeasurable[ℱ t] (fun _ => B) := stronglyMeasurable_const
    have hmul : StronglyMeasurable[ℱ t] fun ω =>
        B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
      have h := hBc.mul hsq
      have heq : (fun ω => B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) =
          (fun _ => B) * fun ω => runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
        funext ω
        simp [Pi.mul_apply]
      rw [heq]
      exact h
    have hAc : StronglyMeasurable[ℱ t] (fun _ => A) := stronglyMeasurable_const
    have hadd : StronglyMeasurable[ℱ t] fun ω =>
        A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
      have h := hAc.add hmul
      have heq : (fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) =
          (fun _ => A) + fun ω => B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
        funext ω
        simp [Pi.add_apply]
      rw [heq]
      exact h
    exact hadd
  have hB_bdd : ∀ᵐ ω ∂μ, ∀ (i : ι), BddAbove (Set.range fun t =>
      A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) := by
    filter_upwards [hbdd] with ω hω i
    obtain ⟨K, hK⟩ := hω
    have hK' : ∀ t i, |x t ω i| ≤ |K| := fun t i => (hK t i).trans (le_abs_self K)
    have hWN : ∀ s, weightedMaxNorm (fun _ => 1) (x s ω) ≤ |K| := by
      intro s
      refine weightedMaxNorm_le (fun _ => one_pos) (abs_nonneg K) (fun i => ?_)
      simpa using hK' s i
    have hsucc : ∀ t, runMax (fun _ => 1) (fun s => x s ω) (t + 1) =
        max (runMax (fun _ => 1) (fun s => x s ω) t)
          (weightedMaxNorm (fun _ => 1) (x (t + 1) ω)) := fun t => rfl
    have hRM : ∀ t, runMax (fun _ => 1) (fun s => x s ω) t ≤ |K| := by
      intro t
      induction t with
      | zero => rw [runMax_zero]; exact hWN 0
      | succ t ih => rw [hsucc t]; exact max_le ih (hWN (t + 1))
    have hRMnn : ∀ t, 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t := by
      intro t
      induction t with
      | zero => rw [runMax_zero]; exact weightedMaxNorm_nonneg (fun _ => one_pos) _
      | succ t ih => rw [hsucc t]; exact ih.trans (le_max_left _ _)
    refine ⟨A + |B| * |K| ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hsq : runMax (fun _ => 1) (fun s => x s ω) t ^ 2 ≤ |K| ^ 2 := by
      have h1 := hRMnn t
      have h2 := hRM t
      gcongr
    have hmul : B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 ≤ |B| * |K| ^ 2 := by
      calc B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2
          ≤ |B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2| := le_abs_self _
        _ = |B| * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := by
            rw [abs_mul, abs_of_nonneg
              (sq_nonneg (runMax (fun _ => 1) (fun s => x s ω) t))]
        _ ≤ |B| * |K| ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg B)
    exact add_le_add le_rfl hmul
  have hW : ∀ᵐ ω ∂μ, ∀ i t, restart (α i) (w i) 0 (t + 1) ω =
      (1 - α i t ω) * restart (α i) (w i) 0 t ω + α i t ω * w i t ω := by
    filter_upwards with ω i t
    simp [restart]
  have hmain := ae_tendsto_zero_and_uniform_tail_fintype
    (W := fun i t ω => restart (α i) (w i) 0 t ω)
    (B := fun i t ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    hα_adapted hB_adapted hw_meas hw hα01 hα_div hα_sq hB_bdd hW
  filter_upwards [hmain] with ω hω
  exact hω.2

/-- **Tsitsiklis (1994), Theorem 3.** On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`), Assumption 5 (positive weights `v`, `0 ≤ β < 1` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v`
for every `y`) and a Borel iteration map. Then almost surely `x(t)` converges to `xstar`. -/
theorem ae_tendsto_of_contraction
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  have hgrowth : ∀ y, weightedMaxNorm v (F y) ≤
      β * weightedMaxNorm v y + (1 + β) * weightedMaxNorm v xstar :=
    fun y => weightedMaxNorm_apply_le_of_contraction hv hβ hF y
  have hbdd := ae_bounded_of_growth hx hτ_le hx0 hw_meas hα_adapted hτ_meas
    hF_meas hw hα01 hα_div hα_sq hv hβ hβ1 hgrowth
  have hx_adapted : StronglyAdapted ℱ x :=
    hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le
  have htail := ae_uniform_tail_restart_of_bounded hx_adapted hw_meas
    hα_adapted hw hα01 hα_div hα_sq hbdd
  filter_upwards [hbdd, htail, hα01, hα_div, hτ_lim] with ω hK hW hα hαd hτl
  exact tendsto_of_contraction_of_restart_tail hx hv hβ1 hF hα hαd hτl hW hK

end Main

end Cslib.MachineLearning.StochasticApproximation.Contraction
