/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import PhyslibExt.Chemistry.Kinetics.RateLaws

/-!
# Lagergren pseudo-first-order sorption

In a batch experiment, let `q_e > 0` be the equilibrium uptake in a fixed unit, `k₁ > 0` the
rate constant in inverse time, and `t ≥ 0` the elapsed time. The uptake starts at zero and its
rate is proportional to the remaining capacity. It increases strictly and is strictly concave,
approaching `q_e` without reaching it at any finite time. Its initial slope is `k₁ * q_e`, and
it reaches half capacity at `log 2 / k₁`.

The formula is defined for all real inputs. The initial-value problem has a unique solution on
the nonnegative half-line, or on all of `ℝ` if the rate law holds everywhere. In the physical
regime the log of the remaining capacity is affine in time, with slope `-k₁` and intercept
`log q_e`. The plot requires a specified or iteratively estimated `q_e`, not an unconditional
two-parameter linear fit. A fit describes uptake; it does not establish a sorption mechanism.

## Reference

- S. Gazvineh, M. Adeli and M. Nemati, “Metal-organic frameworks with linear and branched polyol
  backbones for dye removal”, *Scientific Reports* (2026),
  [equation (3)](https://doi.org/10.1038/s41598-026-37325-0).
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.PseudoFirstOrderSorption

open Filter Set Topology

/-- Lagergren batch uptake `q_e * (1 - exp (-k₁ * t))`, defined for all real inputs. In the
physical regime `q_e > 0`, `k₁ > 0`, `t ≥ 0`, it is the uptake at elapsed time `t` in the same
unit as the equilibrium capacity `q_e`; `k₁` has units of inverse time. It is the unique solution
on `[0, ∞)` starting at zero with rate `k₁` times the remaining capacity. Uptake stays below
`q_e` and tends to it as `t → ∞`. In a fixed uptake unit, the log deficit is `log q_e - k₁ * t`;
plotting it against time requires a specified or iteratively estimated `q_e`.

Source: S. Gazvineh, M. Adeli and M. Nemati, “Metal-organic frameworks with linear and branched
polyol backbones for dye removal”, [Eq. (3)](https://doi.org/10.1038/s41598-026-37325-0). -/
noncomputable def pfoUptake (q_e k₁ t : ℝ) : ℝ := q_e * (1 - Real.exp (-k₁ * t))

/-- Uptake at time zero is zero for every real equilibrium capacity and rate constant. -/
@[simp] theorem pfoUptake_zero (q_e k₁ : ℝ) : pfoUptake q_e k₁ 0 = 0 := by
  simp [pfoUptake]

/-- For all real parameters and times, the remaining capacity is `q_e * exp (-k₁ * t)`. -/
theorem sub_pfoUptake (q_e k₁ t : ℝ) : q_e - pfoUptake q_e k₁ t = q_e * Real.exp (-k₁ * t) := by
  unfold pfoUptake
  ring

/-- For all real `q_e`, `k₁` and `t`, the instantaneous uptake rate is `k₁` times the
remaining capacity. -/
theorem hasDerivAt_pfoUptake (q_e k₁ t : ℝ) :
    HasDerivAt (pfoUptake q_e k₁) (k₁ * (q_e - pfoUptake q_e k₁ t)) t := by
  rw [sub_pfoUptake]
  apply (((((hasDerivAt_id' t).const_mul (-k₁)).exp).const_sub 1).const_mul q_e).congr_deriv
  ring

/-- For any real capacity and rate constant, the initial uptake rate is `k₁ * q_e`. -/
theorem hasDerivAt_pfoUptake_zero (q_e k₁ : ℝ) :
    HasDerivAt (pfoUptake q_e k₁) (k₁ * q_e) 0 := by
  simpa using hasDerivAt_pfoUptake q_e k₁ 0

/-- Positive capacity and rate make the mathematical extension strictly increasing on all of `ℝ`,
including the physical interval `t ≥ 0`. -/
theorem strictMono_pfoUptake {q_e k₁ : ℝ} (he : 0 < q_e) (hk : 0 < k₁) :
    StrictMono (pfoUptake q_e k₁) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hk))) 1) he

/-- With positive capacity and rate, uptake is strictly increasing on physical times `[0, ∞)`. -/
theorem strictMonoOn_pfoUptake {q_e k₁ : ℝ} (he : 0 < q_e) (hk : 0 < k₁) :
    StrictMonoOn (pfoUptake q_e k₁) (Ici 0) := (strictMono_pfoUptake he hk).strictMonoOn _

/-- With positive capacity and rate, uptake at nonnegative time is nonnegative and strictly below
capacity. Equilibrium is never attained at finite physical time. -/
theorem pfoUptake_bounds {q_e k₁ t : ℝ} (he : 0 < q_e) (hk : 0 < k₁) (ht : 0 ≤ t) :
    0 ≤ pfoUptake q_e k₁ t ∧ pfoUptake q_e k₁ t < q_e := by
  constructor
  · simpa using (strictMono_pfoUptake he hk).monotone ht
  · apply sub_pos.mp
    rw [sub_pfoUptake]
    exact mul_pos he (Real.exp_pos _)

/-- Uptake is strictly positive at every positive time if capacity and rate are positive. -/
theorem pfoUptake_pos {q_e k₁ t : ℝ} (he : 0 < q_e) (hk : 0 < k₁) (ht : 0 < t) :
    0 < pfoUptake q_e k₁ t := by
  simpa using strictMono_pfoUptake he hk ht

/-- With positive capacity and rate, the uptake curve is strictly concave on the whole real line:
its slope decreases as the remaining capacity shrinks. -/
theorem strictConcaveOn_pfoUptake {q_e k₁ : ℝ} (he : 0 < q_e) (hk : 0 < k₁) :
    StrictConcaveOn ℝ univ (pfoUptake q_e k₁) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_pfoUptake q_e k₁ t).continuousAt
  · intro a b hab
    rw [(hasDerivAt_pfoUptake q_e k₁ a).deriv, (hasDerivAt_pfoUptake q_e k₁ b).deriv]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (strictMono_pfoUptake he hk hab) q_e) hk

/-- For any real `q_e` and `k₁`, if `q(0) = 0` and `q′(t) = k₁ (q_e - q(t))` for every `t ≥ 0`,
with a two-sided derivative even at `t = 0`, then `q` agrees with `pfoUptake q_e k₁` on `[0, ∞)`. -/
theorem pfoUptake_uniqueOn {q_e k₁ : ℝ} {q : ℝ → ℝ} (h0 : q 0 = 0)
    (hq : ∀ t ≥ 0, HasDerivAt q (k₁ * (q_e - q t)) t) (t : ℝ) (ht : 0 ≤ t) :
    q t = pfoUptake q_e k₁ t := by
  apply (sub_right_inj (a := q_e)).mp
  rw [sub_pfoUptake]
  exact _root_.Chemistry.Kinetics.firstOrderSol_unique q_e k₁ (fun s ↦ q_e - q s)
    (fun s hs ↦ ((hq s hs).const_sub q_e).congr_deriv (by ring)) (by simp [h0]) t ht

/-- For any real `q_e` and `k₁`, suppose `q(0) = 0` and `q′(t) = k₁ (q_e - q(t))` for `t ≥ 0`,
using the right derivative at zero and the two-sided derivative for `t > 0`. Then `q` agrees with
`pfoUptake q_e k₁` on `[0, ∞)`, regardless of its values at negative times. -/
theorem pfoUptake_uniqueWithin {q_e k₁ : ℝ} {q : ℝ → ℝ} (h0 : q 0 = 0)
    (hq : ∀ t ≥ 0, HasDerivWithinAt q (k₁ * (q_e - q t)) (Ici 0) t) :
    EqOn q (pfoUptake q_e k₁) (Ici 0) := by
  let D (t : ℝ) := (q t - pfoUptake q_e k₁ t) * Real.exp (k₁ * t)
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt D 0 (Ici 0) s := by
    have hd := (hq s hs).sub (hasDerivAt_pfoUptake q_e k₁ s).hasDerivWithinAt
    apply (hd.mul ((hasDerivAt_id' s).const_mul k₁).exp.hasDerivWithinAt).congr_deriv
    simp only [Pi.sub_apply]
    ring
  intro t ht
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs ↦ (hD s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hD s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simpa [D, h0, sub_eq_zero] using h

/-- For any real `q_e` and `k₁`, if `q(0) = 0` and the two-sided derivative satisfies
`q′(t) = k₁ (q_e - q(t))` for every `t ∈ ℝ`, then `q = pfoUptake q_e k₁` on all of `ℝ`. -/
theorem pfoUptake_unique {q_e k₁ : ℝ} {q : ℝ → ℝ} (h0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (k₁ * (q_e - q t)) t) : q = pfoUptake q_e k₁ := by
  funext t
  rcases le_total 0 t with ht | ht
  · exact pfoUptake_uniqueOn h0 (fun s _ ↦ hq s) t ht
  · have hrev (s : ℝ) (_ : 0 ≤ s) :
        HasDerivAt (fun u ↦ q (-u)) ((-k₁) * (q_e - q (-s))) s :=
      ((hq (-s)).comp s (hasDerivAt_id' s).neg).congr_deriv (by ring)
    simpa [pfoUptake] using pfoUptake_uniqueOn (q := fun s ↦ q (-s)) (by simpa using h0)
      hrev (-t) (neg_nonneg.mpr ht)

/-- For every real capacity and positive rate, uptake tends to `q_e` as time tends to infinity. -/
theorem tendsto_pfoUptake {q_e k₁ : ℝ} (hk : 0 < k₁) :
    Tendsto (pfoUptake q_e k₁) atTop (𝓝 q_e) := by
  have h := MathlibExt.Biology.Biophysics.CompartmentKinetics.tendsto_exp_neg_mul hk
  unfold pfoUptake
  simpa only [sub_zero, mul_one] using (h.const_sub 1).const_mul q_e

/-- For any real capacity and positive rate, uptake equals half capacity at `log 2 / k₁`. -/
theorem pfoUptake_halfTime {q_e k₁ : ℝ} (hk : 0 < k₁) :
    pfoUptake q_e k₁ (Real.log 2 / k₁) = q_e / 2 := by
  rw [pfoUptake, neg_mul, mul_div_cancel₀ _ hk.ne', Real.exp_neg, Real.exp_log two_pos]
  ring

/-- For positive capacity, the log of the remaining capacity is `log q_e - k₁ * t` for all real
rates and times, in particular throughout the physical interval. Both uptake measurements are in
the same fixed unit. -/
theorem log_sub_pfoUptake {q_e k₁ t : ℝ} (he : 0 < q_e) :
    Real.log (q_e - pfoUptake q_e k₁ t) = Real.log q_e - k₁ * t := by
  rw [sub_pfoUptake, Real.log_mul he.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- For positive capacity, the normalized log deficit is `-k₁ * t` for every real rate and time.
This is the dimensionless form of the physical Lagergren plot. -/
theorem log_one_sub_pfoUptake_div {q_e k₁ t : ℝ} (he : 0 < q_e) :
    Real.log (1 - pfoUptake q_e k₁ t / q_e) = -k₁ * t := by
  rw [← div_self he.ne', ← sub_div, sub_pfoUptake, mul_div_cancel_left₀ _ he.ne', Real.log_exp]

/-- With `0 < q_e` and `q < q_e`, an uptake `q` lies on the model curve exactly when it satisfies
the linear Lagergren plot equation. This holds for every real rate and time, hence also for
`k₁ > 0` and `t ≥ 0`. The strict bound makes the observed deficit a valid logarithm argument. -/
theorem eq_pfoUptake_iff_log {q_e k₁ t q : ℝ} (he : 0 < q_e) (hq : q < q_e) :
    q = pfoUptake q_e k₁ t ↔ Real.log (q_e - q) = Real.log q_e - k₁ * t := by
  rw [← log_sub_pfoUptake (k₁ := k₁) (t := t) he]
  have hp : 0 < q_e - pfoUptake q_e k₁ t := by
    rw [sub_pfoUptake]
    exact mul_pos he (Real.exp_pos _)
  rw [Real.log_injOn_pos.eq_iff (sub_pos.mpr hq) hp]
  exact sub_right_inj.symm

end Domains.Chemistry.Kinetics.PseudoFirstOrderSorption
