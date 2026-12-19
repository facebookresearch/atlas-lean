/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.MaturationSelection
import Mathlib.Tactic.NormNum

/-! # Stem thresholds, equilibrium balance, and accumulated selection

Source: Lorenzi, Marciniak-Czochra and Stiehl, <https://arxiv.org/abs/1907.02842v1>,
Eq. (7), proof of Theorem 1 and Appendix A.
-/

@[expose] public section

open Set

namespace Domains.Biology.Demography.MaturationSelection

/-- The mature mass that makes a stem clone with renewal fraction `a` neutral.

Derived here by solving the zero-net-growth condition.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7). -/
noncomputable def threshold (K a : ℝ) : ℝ := (2 * a - 1) / K

/-- A nonnegative mature mass gives a signal in `(0,1]`.

Derived here from the positive denominator of the feedback.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (5). -/
theorem signal_bounds (K ρ : ℝ) (hK : 0 < K) (hρ : 0 ≤ ρ) :
    0 < signal K ρ ∧ signal K ρ ≤ 1 := by
  have h := mul_nonneg hK.le hρ
  have hd : 0 < 1 + K * ρ := by linarith
  exact ⟨one_div_pos.mpr hd, (div_le_iff₀ hd).mpr (by linarith)⟩

/-- The two daughter fates together add one net cell per mitosis; the
compartment drift can be negative even though the onward flux is positive.

Derived here from the two daughter fractions.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7). -/
theorem selfNet_add_matureFlux (a p s : ℝ) : selfNet a p s + matureFlux a p s = p := by
  unfold selfNet matureFlux
  ring

/-- For positive division rate the sign of net stem growth compares the
feedback mass to the threshold. Division rate does not move the threshold.

Derived here by clearing the positive feedback denominator.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7). -/
theorem net_threshold (K a p ρ : ℝ) (hK : 0 < K) (hp : 0 < p) (hρ : 0 ≤ ρ) :
    (0 < selfNet a p (signal K ρ) ↔ ρ < threshold K a) ∧
    (selfNet a p (signal K ρ) = 0 ↔ ρ = threshold K a) ∧
    (selfNet a p (signal K ρ) < 0 ↔ threshold K a < ρ) := by
  have hd : 0 < 1 + K * ρ := by linarith [mul_nonneg hK.le hρ]
  have he : selfNet a p (signal K ρ) = (2 * a - (1 + K * ρ)) * (p / (1 + K * ρ)) := by
    unfold selfNet signal
    field_simp [hd.ne']
  have hs : 0 < p / (1 + K * ρ) := div_pos hp hd
  rw [he, mul_pos_iff_of_pos_right hs, mul_eq_zero, or_iff_left hs.ne', mul_neg_iff]
  simp only [hs, hs.not_gt, and_false, false_or, and_true]
  unfold threshold
  rw [lt_div_iff₀ hK, eq_div_iff hK.ne', div_lt_iff₀ hK]
  simp only [mul_comm ρ K]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

/-- At the mature mass of a positive neutral resident, fitter stem clones have
positive net growth and less self-renewing clones have negative net growth.
Two neutral resident clones therefore have equal stem renewal fractions.

Derived here by comparing the two clone-specific thresholds under common feedback.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7), Appendix A. -/
theorem compare_at_resident (K ρ A a p pA : ℝ) (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hp : 0 < p) (hpA : 0 < pA) (hA : selfNet A pA (signal K ρ) = 0) :
    (0 < selfNet a p (signal K ρ) ↔ A < a) ∧
    (selfNet a p (signal K ρ) = 0 ↔ a = A) ∧
    (selfNet a p (signal K ρ) < 0 ↔ a < A) := by
  obtain ⟨hp', hz, hn⟩ := net_threshold K a p ρ hK hp hρ
  have hR := (net_threshold K A pA ρ hK hpA hρ).2.1.mp hA
  rw [hp', hz, hn, hR]
  unfold threshold
  simp [div_lt_div_iff_of_pos_right hK, div_left_inj₀ hK.ne', eq_comm]

/-- Every balanced downstream stage determines the previous one by dividing
the downstream loss flux by the incoming transition coefficient. This can
be iterated from mature death back to the stem of a neutral lineage.

Derived here from the triangular stationarity equations.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7), Appendix A. -/
theorem upstream_balance (Q loss previous current : ℝ) (hQ : Q ≠ 0) :
    Q * previous - loss * current = 0 ↔ previous = loss * current / Q := by
  rw [eq_div_iff hQ, mul_comm previous Q, sub_eq_zero]

/-- With the fittest fraction `A`, a clock with zero maximal stem score must
be `t/(2A)`. At this value the signs compare fractions, not division rates.
The equality set of the stem score needs `t>0`; all scores vanish at `t=0`.

Derived here by using the positive rate of one maximizing trait.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eqs. (11)–(13), (31)–(34). -/
theorem growthScore_at_neutral (A a p t J p₀ : ℝ) (hA : 0 < A) (hp₀ : 0 < p₀)
    (hzero : growthScore A p₀ t J = 0) :
    J = t / (2 * A) ∧ growthScore a p t J = p * t * (a / A - 1) := by
  unfold growthScore at *
  have h : 2 * A * J - t = 0 := (mul_eq_zero.mp hzero).resolve_left hp₀.ne'
  have hJ : J = t / (2 * A) := (eq_div_iff (by positivity)).mpr (by nlinarith)
  refine ⟨hJ, ?_⟩
  rw [hJ]
  field_simp [hA.ne']

/-- At a positive neutral time, submaximal fractions give strictly negative
scores, and a score of zero is exactly a tie in the renewal fraction.

Derived here by evaluating the accumulated score at its neutral clock.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, proof of Theorem 1, Part 5. -/
theorem neutral_score_sign (A a p t : ℝ) (hA : 0 < A) (hp : 0 < p) (ht : 0 < t) :
    (growthScore a p t (t / (2 * A)) < 0 ↔ a < A) ∧
    (growthScore a p t (t / (2 * A)) = 0 ↔ a = A) := by
  have hzero : growthScore A p t (t / (2 * A)) = 0 := by
    unfold growthScore
    rw [mul_div_cancel₀ _ (by positivity), sub_self, mul_zero]
  have hpt := mul_pos hp ht
  rw [(growthScore_at_neutral A a p t _ p hA hp hzero).2, mul_neg_iff, mul_eq_zero,
    or_iff_right hpt.ne']
  simp [hpt, hpt.not_gt, div_lt_one hA, sub_eq_zero, div_eq_iff hA.ne']

/-- If two traits share the proliferation rate, the lower-renewal stem profile
is its competitor's profile times the initial-density ratio and exponential
penalty. A tie in the exponent does not imply positive limiting trait mass.

Derived here by dividing the exact stem profiles.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (8), Part 5 of Theorem 1. -/
theorem stem_relative (initial reference a A p t J eps : ℝ) :
    stemProfile initial a p t J eps / stemProfile reference A p t J eps =
      (initial / reference) * Real.exp (-(2 * p * (A - a) * J) / eps) := by
  unfold stemProfile
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  simp only [growthScore, neg_div]
  ring

/-- At a prescribed signal, the three-stage balance profile with prescribed
mature mass. Its divisors are the two onward flux coefficients. For an
isolated discrete resident, the mature mass also sets the feedback signal.

Derived here from the equilibrium equations in ascending order of dependence.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Appendix A, Eq. (68). -/
noncomputable def equilibriumThree (a b p q s d ρ : ℝ) : ℝ × ℝ × ℝ :=
  let middle := d * ρ / matureFlux b q s
  (-selfNet b q s * middle / matureFlux a p s, middle, ρ)

/-- At the prescribed neutral signal, the three-stage profile balances all
three equations when both onward fluxes are nonzero. This is an algebraic
balance, not a positivity or feedback-consistency theorem for the continuous
trait model. For a single discrete resident, biological signs and setting the
mature mass to `(2*a−1)/K` supply those additional conditions.

Derived here by substituting the equilibrium profile into the three equations.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7), Eq. (68). -/
theorem equilibriumThree_balanced (a b p q d ρ : ℝ) (ha : 0 < a)
    (h₁ : matureFlux a p (1 / (2 * a)) ≠ 0) (h₂ : matureFlux b q (1 / (2 * a)) ≠ 0) :
    let s := 1 / (2 * a)
    let u := equilibriumThree a b p q s d ρ
    selfNet a p s * u.1 = 0 ∧
      matureFlux a p s * u.1 + selfNet b q s * u.2.1 = 0 ∧
      matureFlux b q s * u.2.1 - d * u.2.2 = 0 := by
  dsimp only [equilibriumThree]
  have h : selfNet a p (1 / (2 * a)) = 0 := by
    unfold selfNet
    rw [mul_one_div_cancel (by positivity), sub_self, zero_mul]
  rw [h, zero_mul]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp [h₁, h₂] <;> ring

end Domains.Biology.Demography.MaturationSelection
