/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
public import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Magnetization of a two-level paramagnet and Curie's law

The magnetization of independent two-state moments in a field, and its weak-field limit.

## i. Overview

Independent magnetic moments with two orientations along a field `B`, occupied with the
Boltzmann probabilities `Chemistry.FiniteEnsembles.boltzmannProb` at temperature `T`, have mean
moment `μ₀ * tanh (μ₀ * B / (k * T))`. The magnetization is odd, strictly increasing and bounded
by its saturation value, and it is linear in `B` up to a cubic remainder (Curie's law). The
remainder comes from the bound `|tanh y - y| ≤ |y| ^ 3 / 3`.

## ii. Key results

- `WantedExt.Physics.twoLevel_paramagnet_magnetization`, exported as
  `PhyslibExt.Physics.twoLevel_paramagnet_magnetization`: the mean moment and magnetization of a
  two-level paramagnet, their oddness, monotonicity, bound and limits, and Curie's law.

## iii. Table of contents

- A. Bounds on the hyperbolic tangent
- B. The two-level paramagnet

## iv. References

- H. Gould and J. Tobochnik, *Thermal and Statistical Physics*, Chapter 5, the authors' draft of
  13 August 2009, Section 5.1, eqs. (5.1), (5.3), (5.18) and (5.20).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
  New Millennium Edition, Basic Books, 2010, Section 35-4 (not read).

See also `CanonicalEnsemble.twoState` in Physlib, the two-state canonical ensemble with its
probabilities in terms of `tanh`; `Chemistry.FiniteEnsembles` relates its Boltzmann probabilities
to Physlib's canonical ensemble.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace WantedExt.Physics

open Real

/-! ## A. Bounds on the hyperbolic tangent -/

-- The hyperbolic tangent is strictly increasing.
private lemma tanh_strictMono : StrictMono tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [deriv_tanh]
    nlinarith [neg_one_lt_tanh x, tanh_lt_one x]

-- `y ↦ y - tanh y` is monotone, since its derivative is `tanh y ^ 2`.
private lemma sub_tanh_monotone : Monotone fun y : ℝ => y - tanh y := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ => y - tanh y) (1 - (1 - tanh x ^ 2)) x := fun x =>
    (hasDerivAt_id x).sub (hasDerivAt_tanh x)
  refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).deriv]
  nlinarith [sq_nonneg (tanh x)]

-- For `y ≥ 0`, `0 ≤ tanh y ≤ y`.
private lemma tanh_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ tanh y := by
  simpa [tanh_zero] using tanh_strictMono.monotone hy

private lemma tanh_le_self {y : ℝ} (hy : 0 ≤ y) : tanh y ≤ y := by
  have h := sub_tanh_monotone hy
  simp only [tanh_zero, sub_zero] at h
  linarith

-- For `y ≥ 0`, `y - tanh y ≤ y ^ 3 / 3`, since the difference has derivative
-- `y ^ 2 - tanh y ^ 2 ≥ 0` there.
private lemma sub_tanh_le_cube_div_three {y : ℝ} (hy : 0 ≤ y) : y - tanh y ≤ y ^ 3 / 3 := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ => y ^ 3 / 3 - (y - tanh y)) (x ^ 2 - tanh x ^ 2) x := by
    intro x
    have h := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_id' x).sub (hasDerivAt_tanh x))
    have hv : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 - (1 - (1 - tanh x ^ 2)) = x ^ 2 - tanh x ^ 2 := by
      push_cast
      ring
    exact h.congr_deriv hv
  have hmono : MonotoneOn (fun y : ℝ => y ^ 3 / 3 - (y - tanh y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [(hd x).deriv]
    nlinarith [tanh_nonneg_of_nonneg hx0, tanh_le_self hx0]
  have h := hmono Set.self_mem_Ici hy hy
  simp only [tanh_zero] at h
  linarith

-- `|tanh y - y| ≤ |y| ^ 3 / 3` for every real `y`.
private lemma abs_tanh_sub_le (y : ℝ) : |tanh y - y| ≤ |y| ^ 3 / 3 := by
  rcases le_total 0 y with hy | hy
  · have h1 := sub_tanh_le_cube_div_three hy
    have h2 := tanh_le_self hy
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hy]
    linarith
  · have h1 := sub_tanh_le_cube_div_three (neg_nonneg.2 hy)
    have h2 := tanh_le_self (neg_nonneg.2 hy)
    rw [tanh_neg] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hy]
    linarith

/-! ## B. The two-level paramagnet -/

/-- Let `N > 0` independent magnetic moments per unit volume have two states, indexed by the sign
`s ∈ {1, -1}`: moment component `s * μ₀` along a fixed axis, with `μ₀ > 0`, and energy
`-s * μ₀ * B`, where `B` is the component of the field along the same fixed axis. The moment
components, `B` and the magnetization `M` are all signed along that one axis; for `B < 0` the
state `s = 1` has its moment against the field. At temperature `T > 0`, with
`k > 0` Boltzmann's constant, the occupation probabilities are the Boltzmann probabilities
`Chemistry.FiniteEnsembles.boltzmannProb` of the two energies at inverse temperature `1 / (k * T)`,
proportional to `exp (-(energy s) / (k * T))`; the two states are indexed by `Fin 2`, with signs
`![1, -1]`. The mean moment `⟨μ⟩` is the probability-weighted sum of the moment
components, and the magnetization is `M B = N * ⟨μ⟩`. Then for every `B`,
`⟨μ⟩ = μ₀ * tanh (μ₀ * B / (k * T))` and `M B = N * μ₀ * tanh (μ₀ * B / (k * T))`;
`M` is odd and strictly increasing, `|M B| < N * μ₀`, `M B → N * μ₀` as `B → ∞` and
`M B → -(N * μ₀)` as `B → -∞`, and `M B = N * μ₀ ^ 2 / (k * T) * B + O(B ^ 3)` as `B → 0`, with
`B` the variable. The
weak-field susceptibility `N * μ₀ ^ 2 / (k * T)` is proportional to `1 / T` (Curie's law).

For an electron spin with `g`-factor `g`, `μ₀ = g * μ_B / 2` with `μ_B = q_e * ħ / (2 * m)`; the
statement takes `μ₀` as given. States of higher angular momentum are not covered.

Source: H. Gould and J. Tobochnik, *Thermal and Statistical Physics*, Chapter 5, the authors'
draft of 13 August 2009, the version read, Section 5.1, eqs. (5.1), (5.3) and (5.18)
(pp. 231–235), which state the total moment `N * μ * tanh (μ * B / (k * T))` of `N`
noninteracting spins with moments `s * μ`, `s = ±1`, and energies `-s * μ * B`, and eq. (5.20)
(p. 235), which states the Curie form `N * μ ^ 2 / (k * T)` of the susceptibility for
`k * T ≫ μ * B`; the other clauses are derived here.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 35-4, Eqs. (35.8)–(35.25) (not read). -/
public theorem twoLevel_paramagnet_magnetization {N μ₀ k T : ℝ} (hN : 0 < N)
    (hμ : 0 < μ₀) (hk : 0 < k) (hT : 0 < T) :
    let s : Fin 2 → ℝ := ![1, -1]
    let meanMoment : ℝ → ℝ := fun B =>
      ∑ i, Chemistry.FiniteEnsembles.boltzmannProb (fun j => -s j * μ₀ * B) (1 / (k * T)) i *
        (s i * μ₀)
    let M : ℝ → ℝ := fun B => N * meanMoment B
    (∀ B : ℝ, meanMoment B = μ₀ * tanh (μ₀ * B / (k * T)) ∧
      M B = N * μ₀ * tanh (μ₀ * B / (k * T))) ∧
    (∀ B : ℝ, M (-B) = -M B) ∧ StrictMono M ∧ (∀ B : ℝ, |M B| < N * μ₀) ∧
    Tendsto M atTop (𝓝 (N * μ₀)) ∧ Tendsto M atBot (𝓝 (-(N * μ₀))) ∧
    (fun B : ℝ => M B - N * μ₀ ^ 2 / (k * T) * B) =O[𝓝 0] fun B : ℝ => B ^ 3 := by
  intro s meanMoment M
  have hkT : 0 < k * T := mul_pos hk hT
  have hc : 0 < μ₀ / (k * T) := div_pos hμ hkT
  have hNμ : 0 < N * μ₀ := mul_pos hN hμ
  have harg : ∀ B : ℝ, μ₀ * B / (k * T) = μ₀ / (k * T) * B := fun B => by ring
  have hmean : ∀ B : ℝ, meanMoment B = μ₀ * tanh (μ₀ * B / (k * T)) := by
    intro B
    simp only [meanMoment, s, Fin.sum_univ_two, Chemistry.FiniteEnsembles.boltzmannProb,
      Chemistry.FiniteEnsembles.partitionFunction, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [tanh_eq]
    have e1 : -(1 / (k * T)) * (-1 * μ₀ * B) = μ₀ * B / (k * T) := by ring
    have e2 : -(1 / (k * T)) * (-(-1) * μ₀ * B) = -(μ₀ * B / (k * T)) := by ring
    rw [e1, e2]
    have hpos : 0 < exp (μ₀ * B / (k * T)) + exp (-(μ₀ * B / (k * T))) := by positivity
    field_simp
    ring
  have hM : ∀ B : ℝ, M B = N * μ₀ * tanh (μ₀ / (k * T) * B) := fun B => by
    simp only [M, hmean, harg]
    ring
  have hMfun : M = fun B => N * μ₀ * tanh (μ₀ / (k * T) * B) := funext hM
  refine ⟨fun B => ⟨hmean B, by rw [hM, harg]⟩, fun B => ?_, ?_, fun B => ?_, ?_, ?_, ?_⟩
  · rw [hM, hM, mul_neg, tanh_neg]
    ring
  · rw [hMfun]
    exact (tanh_strictMono.comp (strictMono_mul_left_of_pos hc)).const_mul hNμ
  · rw [hM, abs_mul, abs_of_pos hNμ]
    exact mul_lt_of_lt_one_right hNμ (abs_tanh_lt_one _)
  · rw [hMfun]
    have h := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul (N * μ₀)
    simpa [Function.comp_def] using h
  · rw [hMfun]
    have h := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hc)).const_mul (N * μ₀)
    simpa [Function.comp_def] using h
  · refine IsBigO.of_bound (N * μ₀ * ((μ₀ / (k * T)) ^ 3 / 3)) (Eventually.of_forall fun B => ?_)
    have key : M B - N * μ₀ ^ 2 / (k * T) * B =
        N * μ₀ * (tanh (μ₀ / (k * T) * B) - μ₀ / (k * T) * B) := by
      rw [hM]
      field_simp
    have hb := abs_tanh_sub_le (μ₀ / (k * T) * B)
    rw [abs_mul, abs_of_pos hc, mul_pow] at hb
    rw [key, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hNμ, abs_pow]
    calc N * μ₀ * |tanh (μ₀ / (k * T) * B) - μ₀ / (k * T) * B|
        ≤ N * μ₀ * ((μ₀ / (k * T)) ^ 3 * |B| ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hb hNμ.le
      _ = N * μ₀ * ((μ₀ / (k * T)) ^ 3 / 3) * |B| ^ 3 := by ring

end WantedExt.Physics

namespace PhyslibExt.Physics

export WantedExt.Physics (twoLevel_paramagnet_magnetization)

end PhyslibExt.Physics
