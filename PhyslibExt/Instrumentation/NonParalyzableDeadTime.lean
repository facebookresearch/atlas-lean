/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Non-paralyzable dead-time correction

## i. Overview

We take the recorded-rate law `n / (1 + n * τ)` as given. The correction theorem
proves its monotonicity, saturation limit, exact range and inverse, and the
positive-input loss identities. It does not derive the rate law from a stochastic
arrival model.

## ii. References

- Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*,
  [arXiv:2603.23540v2](https://arxiv.org/abs/2603.23540v2), Eq. (1) and the following
  discussion of the non-paralyzable detector's saturation.
-/

open Filter Topology Set

-- Keep the existing qualified name for users and the linked article.
namespace WantedExt.Physics

/-- Let `τ > 0` be the dead time that follows every recorded event, and let the recorded rate of a
steady Poisson stream of true rate `n ≥ 0` be `m n = n / (1 + n * τ)`, where events arriving during
a dead interval are lost and do not extend it. Rates and `1 / τ` have the same unit (counts per
unit time). Then:

1. `m` is strictly increasing on `[0, ∞)`, `m 0 = 0`, `m n < 1 / τ` for every `n ≥ 0`, and `m n`
   tends to `1 / τ` as `n → ∞`;
2. `m` maps `[0, ∞)` bijectively onto `[0, 1 / τ)`, the true rate is recovered from the recorded
   rate by `n = m n / (1 - m n * τ)`, and for every `0 ≤ r < 1 / τ` the rate `r / (1 - r * τ)` is
   nonnegative with recorded rate `r`;
3. for `n > 0` the fraction of events lost is `(n - m n) / n = n * τ / (1 + n * τ)`, which equals
   the fraction `m n * τ` of the time that the counter is dead.

Source: Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*, arXiv:2603.23540v2
(2026), Eq. (1) and the discussion of the non-paralyzable model. -/
public theorem nonParalyzable_deadTime {τ : ℝ} (hτ : 0 < τ) :
    let m : ℝ → ℝ := fun n => n / (1 + n * τ)
    (StrictMonoOn m (Ici 0) ∧ m 0 = 0 ∧ (∀ n ∈ Ici (0 : ℝ), m n < 1 / τ) ∧
      Tendsto m atTop (𝓝 (1 / τ))) ∧
    (BijOn m (Ici 0) (Ico 0 (1 / τ)) ∧ (∀ n ∈ Ici (0 : ℝ), n = m n / (1 - m n * τ)) ∧
      ∀ r ∈ Ico (0 : ℝ) (1 / τ), 0 ≤ r / (1 - r * τ) ∧ m (r / (1 - r * τ)) = r) ∧
    ∀ n : ℝ, 0 < n → (n - m n) / n = n * τ / (1 + n * τ) ∧ n * τ / (1 + n * τ) = m n * τ := by
  let m : ℝ → ℝ := fun n => n / (1 + n * τ)
  have hden {n : ℝ} (hn : 0 ≤ n) : 0 < 1 + n * τ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hn hτ.le)
  have hmono : StrictMonoOn m (Ici 0) := by
    intro a ha b hb hab
    apply (div_lt_div_iff₀ (hden ha) (hden hb)).2
    calc
      a * (1 + b * τ) = a + a * b * τ := by ring
      _ < b + a * b * τ := add_lt_add_left hab _
      _ = b * (1 + a * τ) := by ring
  have hgap {n : ℝ} (hn : 0 ≤ n) : 1 / τ - m n = 1 / (τ * (1 + n * τ)) := by
    dsimp only [m]
    field_simp [hτ.ne', (hden hn).ne']
    ring
  have hbound (n : ℝ) (hn : n ∈ Ici (0 : ℝ)) : m n < 1 / τ := by
    apply sub_pos.mp
    rw [hgap hn]
    exact one_div_pos.mpr (mul_pos hτ (hden hn))
  have hlimit : Tendsto m atTop (𝓝 (1 / τ)) := by
    have hmul : Tendsto (fun n : ℝ => n * τ) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hτ).2 tendsto_id
    have hdenom : Tendsto (fun n : ℝ => 1 + n * τ) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hmul
    have hinv : Tendsto (fun n : ℝ => (τ * (1 + n * τ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_const_mul_atTop_of_pos hτ).2 hdenom)
    have hsub : Tendsto (fun n : ℝ => 1 / τ - (τ * (1 + n * τ))⁻¹) atTop (𝓝 (1 / τ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / τ : ℝ))).sub hinv
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with n hn
    rw [← one_div, ← hgap hn, sub_sub_cancel]
  have hcorr {r : ℝ} (hr : r < 1 / τ) : 0 < 1 - r * τ :=
    sub_pos.mpr ((lt_div_iff₀ hτ).mp hr)
  have hleft (n : ℝ) (hn : n ∈ Ici (0 : ℝ)) : n = m n / (1 - m n * τ) := by
    apply (eq_div_iff (hcorr (hbound n hn)).ne').2
    dsimp only [m]
    field_simp [(hden hn).ne']
    ring
  have hright (r : ℝ) (hr : r ∈ Ico (0 : ℝ) (1 / τ)) :
      0 ≤ r / (1 - r * τ) ∧ m (r / (1 - r * τ)) = r := by
    have hrden := hcorr hr.2
    let n := r / (1 - r * τ)
    have hn : 0 ≤ n := div_nonneg hr.1 hrden.le
    refine ⟨hn, ?_⟩
    change n / (1 + n * τ) = r
    apply (div_eq_iff (hden hn).ne').2
    dsimp only [n]
    field_simp [hrden.ne']
    ring
  have hbij : BijOn m (Ici 0) (Ico 0 (1 / τ)) := by
    refine ⟨fun n hn => ⟨div_nonneg hn (hden hn).le, hbound n hn⟩, hmono.injOn, ?_⟩
    intro r hr
    exact ⟨r / (1 - r * τ), (hright r hr).1, (hright r hr).2⟩
  refine ⟨⟨hmono, by simp, hbound, hlimit⟩, ⟨hbij, hleft, hright⟩, ?_⟩
  intro n hn
  constructor
  · dsimp only [m]
    field_simp [hn.ne', (hden hn.le).ne']
    ring
  · exact (div_mul_eq_mul_div _ _ _).symm

end WantedExt.Physics
