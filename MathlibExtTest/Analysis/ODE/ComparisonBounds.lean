/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-!
# Tests for the scalar comparison bounds

* `abs_le_of_decay` on `w(t) = e^{-2t}`, `a ≡ 2`, `g ≡ 0`, `λ = 1`: `|w t| ≤ e^{-t}`, a
  strict improvement on the trivial bound only because `a ≥ λ`;
* `abs_le_of_drift` on `d(t) = t`, `d' ≡ 1`, `H(t) = t`: the bound `|d t| ≤ |d 0| + H t` is
  attained with equality, so the drift constant cannot be lowered;
* `le_of_decay` with forcing `g ≡ 1` and `w ≡ 1`, `a ≡ 1`, `λ = 1`: the steady state `w ≡ G/λ`
  shows the `G/λ` term is needed;
* `le_of_decay_from` on `w(t) = 1 + e^{-(t - 3)}`, `a ≡ 1`, `g ≡ 1`, from `T = 3`: the bound
  `w t ≤ |w 3| e^{-(t - 3)} + 1`, which exceeds `w t` by `e^{-(t - 3)}`;
* `tendsto_zero_of_decay` on `w(t) = e^{-2t}` with `a ≡ 2`, `λ = 1`, from `T = 5`.
-/

open Real Set

namespace MathlibExtTest.Analysis.ODE.ComparisonBounds

open MathlibExt.Analysis.ODE.ComparisonBounds

/-- Pure decay: `e^{-2t} ≤ e^{-t}` through `abs_le_of_decay`. -/
example {t : ℝ} (ht : 0 ≤ t) : |exp (-2 * t)| ≤ exp (-t) := by
  have := abs_le_of_decay (w := fun r ↦ exp (-2 * r)) (a := fun _ ↦ 2) (g := fun _ ↦ 0)
    (lam := 1) (G := 0) one_pos
    (fun r _ ↦ by
      have h := ((hasDerivAt_id' r).const_mul (-2)).exp
      convert h using 1; simp; ring)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by simp) ht
  simpa using this

/-- Drift with equality: `d(t) = t`, `H(t) = t`. -/
example {t : ℝ} (ht : 0 ≤ t) : |t| ≤ |(0 : ℝ)| + t :=
  abs_le_of_drift (d := id) (d' := fun _ ↦ 1) (H := id) (h := fun _ ↦ 1)
    (fun r _ ↦ hasDerivAt_id r) (fun r _ ↦ hasDerivAt_id r) rfl (fun _ hr ↦ hr)
    (fun _ _ _ ↦ le_rfl) (fun r hr hd ↦ by norm_num) ht

/-- Steady state `w ≡ 1` of `w' = -w + 1` meets the bound `|w 0| e^{-t} + G/λ`. -/
example {t : ℝ} (ht : 0 ≤ t) : (1 : ℝ) ≤ |1| * exp (-1 * t) + 1 / 1 :=
  le_of_decay (w := fun _ ↦ 1) (a := fun _ ↦ 1) (g := fun _ ↦ 1) (lam := 1) (G := 1) one_pos
    zero_le_one (fun r _ ↦ (hasDerivAt_const r (1 : ℝ)).congr_deriv (by ring))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ht

-- The trajectory y(t) = exp(-t) is nonzero at t = 1 directly by positivity of the exponential.
example : exp (-(1 : ℝ)) ≠ 0 := (exp_pos _).ne'

-- The comparison lemma gives the same result on [0, 1], with a(x) = x and g(t) = -1.
open MeasureTheory in
example : exp (-(1 : ℝ)) ≠ 0 := by
  have hdiv : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / x) = ⊤ := by
    simp only [one_div]
    by_contra! hfinite
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun x : ℝ ↦ x⁻¹) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ inv_nonneg.mpr hx.1.le
    have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ⟨measurable_inv.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.mpr hfinite)⟩
    simp [intervalIntegrable_inv_iff] at hint
  refine ne_zero_of_lintegral_one_div_eq_top (a := id) (y := fun t ↦ exp (-t)) (K := 1)
    continuous_id.continuousOn (fun _ hx ↦ hx) zero_lt_one
    (continuous_exp.comp continuous_neg).continuousOn (fun _ _ ↦ exp_pos _) ?_ hdiv
  intro t _
  exact ⟨-1, le_rfl, by simpa using ((hasDerivAt_id' t).neg.exp)⟩

/-- From a later time: `w(t) = 1 + e^{-(t - 3)}` solves `w' = -w + 1` and meets the bound. -/
example {t : ℝ} (ht : 3 ≤ t) :
    1 + exp (-(t - 3)) ≤ |1 + exp (-(3 - 3))| * exp (-1 * (t - 3)) + 1 / 1 := by
  have := le_of_decay_from (w := fun r ↦ 1 + exp (-(r - 3))) (a := fun _ ↦ 1) (g := fun _ ↦ 1)
    (lam := 1) (G := 1) (T := 3) one_pos zero_le_one
    (fun r _ ↦ by
      have h := (((hasDerivAt_id' r).sub_const 3).neg.exp).const_add 1
      convert h using 1
      simp only [Pi.neg_apply]
      ring_nf)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ht
  simpa using this

/-- Decay to zero from `T = 5`: `e^{-2t} → 0`. -/
example : Filter.Tendsto (fun t : ℝ ↦ exp (-2 * t)) Filter.atTop (nhds 0) :=
  tendsto_zero_of_decay (a := fun _ ↦ 2) (lam := 1) (T := 5) one_pos
    (fun r _ ↦ by
      have h := ((hasDerivAt_id' r).const_mul (-2)).exp
      convert h using 1; simp; ring)
    (fun _ _ ↦ by norm_num)

end MathlibExtTest.Analysis.ODE.ComparisonBounds
