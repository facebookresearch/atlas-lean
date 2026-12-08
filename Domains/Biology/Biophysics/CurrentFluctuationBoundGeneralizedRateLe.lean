/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Domains.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe


/-!
# Dissipation bounds every generalized current

This module defines the entropy production rate `entropyRate`, the generalized current
`generalizedCurrent` and its contracted rate function `generalizedRate`. The remaining notions
(the edge function, currents, traffic, forces, conservative currents, contracted rate functions
and the Markov-chain setting) are the background the bound builds on, defined here alongside
the new notions. For `Setting r π` and weights with nonzero stationary generalized current, it
proves the quadratic dissipation bound for every real target. The proof bounds the edge function
using concavity of the inverse hyperbolic sine and the force identity, then uses the stationary
density and a scalar multiple of its conservative current in the two infima.

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eqs. (4)–(5), with the
per-edge bound Eq. (12) and the force identity used in the proof (arXiv:1512.02212).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

open Finset
open scoped ENNReal

variable {N : ℕ}

/-- The total entropy production rate `Σ^π = ∑_{y<z} j^π(y, z) F(y, z)`. -/
noncomputable def entropyRate (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, meanCurrent r π e.1 e.2 * force r π e.1 e.2

/-- The generalized current `j_d = ∑_{y<z} d(y, z) j(y, z)`. -/
noncomputable def generalizedCurrent (r : Fin N → Fin N → ℝ) (d j : Fin N → Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, d e.1 e.2 * j e.1 e.2

/-- The rate function of a generalized current, `I(j_d = x) = inf {I(j) | j conservative with
∑_{y<z} d(y, z) j(y, z) = x}`, with values in `[0, ∞]`. On an infeasible value `x`, attained by no
conservative current (for example `d = 0` and `x ≠ 0`), the infimum is over the empty set and the
rate is `+∞`. In the setting `Setting r π`, where `π` is stationary, `j_d^π ≠ 0` makes every real
`x` feasible (scale the stationary current `j^π`, which stationarity makes conservative), and the
rate is then finite by `generalizedRate_le`. A nonzero `j_d^p` for a law `p` that is not
stationary gives neither: with two states, unit rates both ways, `d = 1` and `p = (3/4, 1/4)`,
`j^p ≠ 0`, yet the only conservative current is `0`, so the rate at `x = 1` is `+∞`. -/
noncomputable def generalizedRate (r : Fin N → Fin N → ℝ) (d : Fin N → Fin N → ℝ) (x : ℝ) :
    ℝ≥0∞ :=
  ⨅ (j : Fin N → Fin N → ℝ) (_ : Conservative r j ∧ generalizedCurrent r d j = x), currentRate r j

private lemma psi_one_bound_pos (x b : ℝ) (hb : 0 < b) :
    psi x b 1 ≤ (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
  let D : ℝ → ℝ := fun t => (t ^ 2 + b ^ 2) * Real.arsinh b / (2 * b) -
    t * Real.arsinh t + Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + b ^ 2)
  have hD (t : ℝ) : HasDerivAt D (t * Real.arsinh b / b - Real.arsinh t) t := by
    have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hd := (((((hasDerivAt_id t).pow 2).add_const (b ^ 2)).mul_const
      (Real.arsinh b)).div_const (2 * b)).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_arsinh t))
    have hd' := (hd.add ((((hasDerivAt_id t).pow 2).const_add 1).sqrt
      (by dsimp; positivity))).sub_const (Real.sqrt (1 + b ^ 2))
    convert hd' using 1 <;> dsimp [D]
    field_simp
    ring
  have hconcave : ConcaveOn ℝ (Set.Ici 0) Real.arsinh := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      Real.continuous_arsinh.continuousOn Real.differentiable_arsinh.differentiableOn
    intro u hu v hv huv
    rw [(Real.hasDerivAt_arsinh u).deriv, (Real.hasDerivAt_arsinh v).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
    have hs : Real.sqrt (1 + u ^ 2) ≤ Real.sqrt (1 + v ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact inv_anti₀ (by positivity) hs
  have hratio : AntitoneOn (fun t : ℝ => Real.arsinh t / t) (Set.Ioi 0) := by
    intro u hu v hv huv
    simpa [slope_def_field] using
      hconcave.antitoneOn_slope_gt (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        ⟨hu.le, hu⟩ ⟨hv.le, hv⟩ huv
  have hmin : IsMinOn D (Set.Ici 0) b := by
    apply isMinOn_Ici_of_deriv (hD 0).continuousAt (hD b).continuousAt
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [(hD t).deriv]
      have hh := (mul_le_mul_of_nonneg_left (hratio ht.1 hb ht.2.le) ht.1.le)
      exact sub_nonpos.mpr (by
        simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ ht.1.ne'] using hh)
    · intro t ht
      rw [(hD t).deriv]
      have ht0 := hb.trans ht
      have hh := (mul_le_mul_of_nonneg_left (hratio hb ht0 ht.le) ht0.le)
      exact sub_nonneg.mpr (by
        simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ ht0.ne'] using hh)
  have hzero : D b = 0 := by
    dsimp [D]
    field_simp
    ring
  have hnonneg : 0 ≤ D x := by
    rcases le_total 0 x with hx | hx
    · simpa [hzero] using hmin hx
    · have heven : D (-x) = D x := by simp [D, Real.arsinh_neg]
      simpa [hzero, heven] using hmin (neg_nonneg.mpr hx)
  unfold psi
  simp only [div_one, one_pow]
  dsimp [D] at hnonneg
  have heq : (x - b) ^ 2 * Real.arsinh b / (2 * b) -
      (x * (Real.arsinh x - Real.arsinh b) -
        (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + b ^ 2))) = D x := by
    dsimp [D]
    field_simp
    ring
  linarith

private lemma log_force (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u / v) = 2 * Real.arsinh ((u - v) / (2 * Real.sqrt (u * v))) := by
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hss : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_pos hu hv).le
  have hroot : Real.sqrt (1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2) =
      (u + v) / (2 * Real.sqrt (u * v)) := by
    have heq : 1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2 =
        ((u + v) / (2 * Real.sqrt (u * v))) ^ 2 := by
      field_simp
      nlinarith
    rw [heq]
    exact Real.sqrt_sq (by positivity)
  apply Real.exp_injective
  rw [Real.exp_log (div_pos hu hv), two_mul, Real.exp_add, Real.exp_arsinh, hroot]
  field_simp
  nlinarith

private lemma scaled_conservative (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ)
    (h : Setting r π) (k : ℝ) : Conservative r (fun y z => k * meanCurrent r π y z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z
    dsimp [meanCurrent]
    ring
  · intro y z hr
    have hz : r z y = 0 := by
      apply le_antisymm ?_ (h.r_nonneg z y)
      by_contra hh
      have hp := h.r_symm_pos z y (lt_of_not_ge hh)
      simp [hr] at hp
    simp [meanCurrent, hr, hz]
  · intro y
    rw [← Finset.mul_sum]
    simp only [meanCurrent, Finset.sum_sub_distrib, ← Finset.mul_sum, h.stationary]
    simp

private lemma scaled_level_bound (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ)
    (h : Setting r π) (k : ℝ) :
    levelTwoFiveRate r π (fun y z => k * meanCurrent r π y z) ≤
      (k - 1) ^ 2 / 4 * entropyRate r π := by
  unfold levelTwoFiveRate entropyRate
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have hr : 0 < r e.1 e.2 := (Finset.mem_filter.mp he).2.2
  have hu : 0 < π e.1 * r e.1 e.2 := mul_pos (h.π_pos _) hr
  have hv : 0 < π e.2 * r e.2 e.1 := mul_pos (h.π_pos _) (h.r_symm_pos _ _ hr)
  have ht : traffic r π e.1 e.2 =
      2 * Real.sqrt ((π e.1 * r e.1 e.2) * (π e.2 * r e.2 e.1)) := by
    unfold traffic
    congr 2
    ring
  have hforce : force r π e.1 e.2 =
      2 * Real.arsinh (meanCurrent r π e.1 e.2 / traffic r π e.1 e.2) := by
    rw [force, meanCurrent, ht]
    exact log_force _ _ hu hv
  have ha : 0 < traffic r π e.1 e.2 := by rw [ht]; positivity
  have hb := h.current_ne_zero e he
  have hone : ∀ x b : ℝ, b ≠ 0 →
      psi x b 1 ≤ (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
    intro x b hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle := psi_one_bound_pos (-x) (-b) (neg_pos.mpr hneg)
      have hpsi : psi (-x) (-b) 1 = psi x b 1 := by
        simp only [psi, neg_div, Real.arsinh_neg, neg_sq]
        ring
      have hcost : (-x - -b) ^ 2 * Real.arsinh (-b) / (2 * -b) =
          (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
        rw [Real.arsinh_neg]
        ring
      simpa only [hpsi, hcost] using hle
    · exact psi_one_bound_pos x b hpos
  have hscale : ∀ j b a : ℝ, 0 < a → b ≠ 0 →
      psi j b a ≤ (j - b) ^ 2 * Real.arsinh (b / a) / (2 * b) := by
    intro j b a hpos hne
    have hsqrt (x : ℝ) : Real.sqrt (a ^ 2 + x ^ 2) =
        a * Real.sqrt (1 + (x / a) ^ 2) := by
      calc
        Real.sqrt (a ^ 2 + x ^ 2) = Real.sqrt (a ^ 2 * (1 + (x / a) ^ 2)) := by
          congr 1
          field_simp
        _ = a * Real.sqrt (1 + (x / a) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hpos.le]
    have hmul : psi j b a = a * psi (j / a) (b / a) 1 := by
      unfold psi
      rw [hsqrt j, hsqrt b]
      simp only [div_one, one_pow]
      field_simp
    rw [hmul]
    have hle := mul_le_mul_of_nonneg_left
      (hone (j / a) (b / a) (div_ne_zero hne hpos.ne')) hpos.le
    convert hle using 1
    field_simp
  have hh := hscale (k * meanCurrent r π e.1 e.2) (meanCurrent r π e.1 e.2)
    (traffic r π e.1 e.2) ha hb
  rw [hforce]
  convert hh using 1
  field_simp
  ring

/-- **Dissipation bounds every generalized current** (Gingrich et al. 2016, Eqs. (4)–(5)). In
the setting `Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary
current on every edge of positive rate, as in `currentRate_le`), for every weight `d` with
`j_d^π = ∑_{y<z} d(y, z) j^π(y, z) ≠ 0` and every real `x`,
`I(j_d = x) ≤ (x - j_d^π)² Σ^π / (4 (j_d^π)²)` in `[0, ∞]` (the right side is a nonnegative real
number; in particular every `x` is feasible and `I(j_d = x)` is finite). Eq. (5) is the case
`d = F`.

Source: Gingrich, Horowitz, Perunov and England (2016), Eqs. (4)–(5). -/
public theorem generalizedRate_le (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (d : Fin N → Fin N → ℝ) (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0) (x : ℝ) :
    generalizedRate r d x ≤ ENNReal.ofReal ((x - generalizedCurrent r d (meanCurrent r π)) ^ 2 *
      entropyRate r π / (4 * generalizedCurrent r d (meanCurrent r π) ^ 2))
    := by
  classical
  let J := generalizedCurrent r d (meanCurrent r π)
  let j := fun y z => (x / J) * meanCurrent r π y z
  have hJ : J ≠ 0 := hd
  have hj : Conservative r j := scaled_conservative r π h (x / J)
  have hx : generalizedCurrent r d j = x := by
    unfold generalizedCurrent j
    simp_rw [← mul_assoc, mul_comm (d _ _) (x / J), mul_assoc]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ x hd
  have hcost : (x / J - 1) ^ 2 / 4 * entropyRate r π =
      (x - J) ^ 2 * entropyRate r π / (4 * J ^ 2) := by
    field_simp [hJ]
  calc
    generalizedRate r d x ≤ currentRate r j :=
      iInf_le_of_le j (iInf_le_of_le ⟨hj, hx⟩ le_rfl)
    _ ≤ ENNReal.ofReal (levelTwoFiveRate r π j) := by
      rw [currentRate, ite_eq_left hj]
      exact iInf_le_of_le π (iInf_le_of_le ⟨h.π_pos, h.sum_π⟩ le_rfl)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      simpa only [hcost] using scaled_level_bound r π h (x / J))

end WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
