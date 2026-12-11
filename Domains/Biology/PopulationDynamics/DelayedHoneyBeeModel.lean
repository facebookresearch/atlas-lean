/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.DiscreteDelay
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The delayed brood–adult honey bee model

In model (1) of Chen et al., a cohort recruited at time `t - τ` matures at time `t` with
survival probability `exp (-db * τ)`. Brood at time zero counts surviving cohorts, not an
independent initial stock. At an interior equilibrium the two balance equations reduce to a
monic quadratic in adult abundance. Its half-sum of roots is `midpoint`; their product is `K`.
The sign tests for the characteristic equation below do not by themselves assert stability of
the nonlinear system.

## Reference

Jun Chen, Komi Messan, Marisabel Rodriguez Messan, Gloria DeGrandi-Hoffman, Dingyong Bai and
Yun Kang, *How to model honeybee population dynamics: stage structure and seasonality*,
arXiv:2003.09796, https://doi.org/10.48550/arXiv.2003.09796, model (1), §3 and Appendix.
-/

@[expose] public section

namespace Domains.Biology.DelayedHoneyBee

open Set MeasureTheory

/-- Parameters of the constant-rate brood–adult model.
The egg-laying rate `r`, half-saturation parameter `K`, death rates `db, dh` and delay `τ`
are strictly positive; brood regulation `α` is nonnegative.
Sources: Chen et al., arXiv:2003.09796, model (1) and Table 1. -/
structure Parameters where
  r : ℝ
  K : ℝ
  α : ℝ
  db : ℝ
  dh : ℝ
  τ : ℝ
  r_pos : 0 < r
  K_pos : 0 < K
  α_nonneg : 0 ≤ α
  db_pos : 0 < db
  dh_pos : 0 < dh
  τ_pos : 0 < τ

namespace Parameters

/-- Fraction of a cohort surviving the positive maturation delay `τ` at brood mortality `db > 0`:
`exp (-(db * τ))`.
Sources: Chen et al., arXiv:2003.09796, equation (1). -/
noncomputable def survival (p : Parameters) : ℝ := Real.exp (-(p.db * p.τ))

/-- Brood recruitment `r H² / (K + H² + α B)` for real brood `B` and adult `H`. The denominator
is positive in the biological quadrant (`K > 0`, `α ≥ 0`); outside it Lean division is total.
Sources: Chen et al., arXiv:2003.09796, equation (1). -/
noncomputable def recruitment (p : Parameters) (B H : ℝ) : ℝ :=
  p.r * H ^ 2 / (p.K + H ^ 2 + p.α * B)

/-- For present brood/adults `B,H` and their values `Bd,Hd` one delay ago, the two rates are
`(Φ(B,H) - db B - S Φ(Bd,Hd), S Φ(Bd,Hd) - dh H)`, with `S = exp (-(db * τ))`.
Sources: Chen et al., arXiv:2003.09796, equation (1). -/
noncomputable def rates (p : Parameters) (B H Bd Hd : ℝ) : ℝ × ℝ :=
  (p.recruitment B H - p.db * B - p.survival * p.recruitment Bd Hd,
    p.survival * p.recruitment Bd Hd - p.dh * H)

/-- A compatible solution of model (1): `B,H` are continuous on `[-τ,∞)`, nonnegative on
`[-τ,0]`, `B(0) = ∫₋τ⁰ exp(db s) Φ(B(s),H(s)) ds`, and for every `t ≥ 0` their right
derivatives equal the two model rates at the present state and the state at `t - τ`.
No sign condition is imposed at positive times.
Sources: Chen et al., arXiv:2003.09796, equation (1) and Theorem 3.1. -/
structure IsSolution (p : Parameters) (B H : ℝ → ℝ) : Prop where
  brood_cont : ContinuousOn B (Ici (-p.τ))
  adult_cont : ContinuousOn H (Ici (-p.τ))
  history : ∀ s ∈ Icc (-p.τ) 0, 0 ≤ B s ∧ 0 ≤ H s
  compatible : B 0 = ∫ s in (-p.τ)..0, Real.exp (p.db * s) * p.recruitment (B s) (H s)
  derivatives : ∀ t, 0 ≤ t →
    let v := p.rates (B t) (H t) (B (t - p.τ)) (H (t - p.τ))
    HasDerivWithinAt B v.1 (Ici t) t ∧ HasDerivWithinAt H v.2 (Ici t) t

/-- An interior equilibrium is a strictly positive brood/adult pair at which both rates vanish
when the past state equals the present one.
Sources: Chen et al., arXiv:2003.09796, equations (4)–(5). -/
def Interior (p : Parameters) (B H : ℝ) : Prop :=
  0 < B ∧ 0 < H ∧ p.rates B H B H = (0, 0)

/-- The brood-to-adult equilibrium ratio `dh (exp (db τ) - 1) / db`, for positive death rates
and maturation delay.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1 (the pair displayed there). -/
noncomputable def ratio (p : Parameters) : ℝ := p.dh * (Real.exp (p.db * p.τ) - 1) / p.db

/-- Half the coefficient of `H` on the right of the equilibrium equation `H² + K = 2 m H`:
`m = (r exp (-(db τ)) / dh - α dh (exp (db τ) - 1) / db) / 2`.
Sources: derived from Chen et al., arXiv:2003.09796, equation (7). -/
noncomputable def midpoint (p : Parameters) : ℝ :=
  (p.r * p.survival / p.dh - p.α * p.ratio) / 2

/-- The dimensionless threshold `Θ = midpoint / √K`, for `K > 0`.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1. -/
noncomputable def threshold (p : Parameters) : ℝ := p.midpoint / Real.sqrt p.K

/-- Lower candidate adult abundance `m - √(m² - K)`; it is a positive equilibrium adult
abundance when `m ≥ √K`. The formula uses the total real square root.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1 and equation (7). -/
noncomputable def lower (p : Parameters) : ℝ := p.midpoint - Real.sqrt (p.midpoint ^ 2 - p.K)

/-- Upper candidate adult abundance `m + √(m² - K)`; it is a positive equilibrium adult
abundance when `m ≥ √K`. The formula uses the total real square root.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1 and equation (7). -/
noncomputable def upper (p : Parameters) : ℝ := p.midpoint + Real.sqrt (p.midpoint ^ 2 - p.K)

private theorem surv_pos (p : Parameters) : 0 < p.survival := Real.exp_pos _

private theorem ratio_pos (p : Parameters) : 0 < p.ratio :=
  div_pos (mul_pos p.dh_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos p.db_pos p.τ_pos))))
    p.db_pos

private theorem den_pos (p : Parameters) {B : ℝ} (hB : 0 ≤ B) (H : ℝ) :
    0 < p.K + H ^ 2 + p.α * B := by
  linarith [p.K_pos, sq_nonneg H, mul_nonneg p.α_nonneg hB]

private theorem inv_surv (p : Parameters) : p.survival * Real.exp (p.db * p.τ) = 1 := by
  rw [survival, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]

/-- The dimensionless threshold in the original parameters, with `db, dh, K > 0`.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1. -/
theorem threshold_formula (p : Parameters) : p.threshold =
    (p.db * p.r - p.α * p.dh ^ 2 * Real.exp (p.db * p.τ) * (Real.exp (p.db * p.τ) - 1)) /
      (2 * p.dh * p.db * Real.exp (p.db * p.τ) * Real.sqrt p.K) := by
  unfold threshold midpoint survival ratio
  rw [Real.exp_neg]
  field_simp [p.db_pos.ne', p.dh_pos.ne', (Real.sqrt_pos.2 p.K_pos).ne']
  <;> ring

/-- The zero brood/adult pair always has both rates zero on its constant history.
Sources: Chen et al., arXiv:2003.09796, Theorem 3.2. -/
theorem extinction_equilibrium (p : Parameters) : p.rates 0 0 0 0 = (0, 0) := by
  simp [rates, recruitment]

/-- For any real `B,H`, the pair is an interior equilibrium if and only if `H > 0`,
`B = dh (exp (db τ) - 1) H / db`, and `H² + K = 2 midpoint H`.
Sources: Chen et al., arXiv:2003.09796, equations (4)–(7) and Proposition 3.1. -/
theorem interior_iff (p : Parameters) (B H : ℝ) : p.Interior B H ↔
    0 < H ∧ B = p.ratio * H ∧ H ^ 2 + p.K = 2 * p.midpoint * H := by
  have hr : p.ratio * p.db = p.dh * (Real.exp (p.db * p.τ) - 1) :=
    div_mul_cancel₀ _ p.db_pos.ne'
  have hm : 2 * p.midpoint = p.r * p.survival / p.dh - p.α * p.ratio := by
    unfold midpoint; ring
  have hs := p.inv_surv
  constructor
  · rintro ⟨hB, hH, hz⟩
    have hb := congrArg Prod.fst hz
    have ha := congrArg Prod.snd hz
    change p.recruitment B H - p.db * B - p.survival * p.recruitment B H = 0 at hb
    change p.survival * p.recruitment B H - p.dh * H = 0 at ha
    have hF : p.recruitment B H = Real.exp (p.db * p.τ) * (p.dh * H) := by
      linear_combination Real.exp (p.db * p.τ) * ha - p.recruitment B H * hs
    have hratio : B = p.ratio * H := by
      apply mul_right_cancel₀ p.db_pos.ne'
      linear_combination -hb - ha + hF - H * hr
    refine ⟨hH, hratio, ?_⟩
    have hden := (p.den_pos hB.le H).ne'
    unfold recruitment at ha
    field_simp [hden] at ha
    rw [hm, sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff p.dh_pos.ne']
    apply mul_right_cancel₀ hH.ne'
    rw [hratio] at ha ⊢
    linear_combination -ha
  · rintro ⟨hH, rfl, hq⟩
    have hB := mul_pos p.ratio_pos hH
    refine ⟨hB, hH, Prod.ext ?_ ?_⟩
    all_goals
      have hden := (p.den_pos hB.le H).ne'
      have hf : p.survival * p.recruitment (p.ratio * H) H = p.dh * H := by
        rw [hm, sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff p.dh_pos.ne'] at hq
        unfold recruitment
        field_simp [hden]
        linear_combination -H * hq
    · change p.recruitment (p.ratio * H) H - p.db * (p.ratio * H) -
          p.survival * p.recruitment (p.ratio * H) H = 0
      linear_combination Real.exp (p.db * p.τ) * hf - p.recruitment (p.ratio * H) H * hs -
        hf - H * hr
    · exact sub_eq_zero.mpr hf

private theorem sK (p : Parameters) : Real.sqrt p.K ^ 2 = p.K := Real.sq_sqrt p.K_pos.le

private theorem midpoint_gt (p : Parameters) (h : 1 < p.threshold) :
    Real.sqrt p.K < p.midpoint := by simpa [threshold] using
      (lt_div_iff₀ (Real.sqrt_pos.2 p.K_pos)).mp h

private theorem roots (p : Parameters) (hm : Real.sqrt p.K ≤ p.midpoint) :
    p.lower * p.upper = p.K ∧ 0 < p.lower ∧
      ∀ H : ℝ, H ^ 2 + p.K = 2 * p.midpoint * H ↔ H = p.lower ∨ H = p.upper := by
  have h0 := Real.sqrt_pos.2 p.K_pos
  have hd : 0 ≤ p.midpoint ^ 2 - p.K := by
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg (h0.le.trans hm) h0.le), p.sK]
  have hd' := Real.sq_sqrt hd
  have prod : p.lower * p.upper = p.K := by unfold lower upper; nlinarith only [hd']
  have upper_pos : 0 < p.upper := add_pos_of_pos_of_nonneg (h0.trans_le hm) (Real.sqrt_nonneg _)
  refine ⟨prod, pos_of_mul_pos_left (prod ▸ p.K_pos) upper_pos.le, fun H => ?_⟩
  rw [← sub_eq_zero, ← sub_eq_zero (a := H) (b := p.lower),
    ← sub_eq_zero (a := H) (b := p.upper), ← mul_eq_zero]
  congr 1
  unfold lower upper
  nlinarith only [hd']

/-- If `Θ > 1`, the two interior equilibria are exactly `(ratio L,L)` and `(ratio U,U)`
with `L = midpoint - √(midpoint² - K)` and `U = midpoint + √(midpoint² - K)`;
`0 < L < √K < U` and `L U = K`.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1 and proof of Theorem 3.3. -/
theorem two_equilibria (p : Parameters) (h : 1 < p.threshold) :
    0 < p.lower ∧ p.lower < Real.sqrt p.K ∧ Real.sqrt p.K < p.upper ∧
      p.lower * p.upper = p.K ∧ ∀ B H, p.Interior B H ↔
        (B = p.ratio * H ∧ (H = p.lower ∨ H = p.upper)) := by
  have hm := p.midpoint_gt h
  obtain ⟨hp, hlo, hq⟩ := p.roots hm.le
  have hhi : Real.sqrt p.K < p.upper := lt_add_of_lt_of_nonneg hm (Real.sqrt_nonneg _)
  have hlow : p.lower < Real.sqrt p.K := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hhi hlo, mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg p.K),
      p.sK]
  refine ⟨hlo, hlow, hhi, hp, fun B H => ?_⟩
  rw [p.interior_iff, hq]
  constructor
  · exact And.right
  · rintro ⟨hb, hh⟩
    exact ⟨hh.elim (fun e => e ▸ hlo) (fun e => e ▸ (Real.sqrt_pos.2 p.K_pos).trans hhi), hb, hh⟩

/-- If `Θ = 1`, the only interior equilibrium has adult coordinate `√K` and brood coordinate
`ratio √K`. If `Θ < 1`, there is no interior equilibrium.
Sources: Chen et al., arXiv:2003.09796, Proposition 3.1; the subcritical exclusion follows
from equation (7) by completing the square. -/
theorem critical_and_subcritical (p : Parameters) (B H : ℝ) :
    (p.threshold = 1 → (p.Interior B H ↔ B = p.ratio * Real.sqrt p.K ∧ H = Real.sqrt p.K)) ∧
    (p.threshold < 1 → ¬p.Interior B H) := by
  have hk := Real.sqrt_pos.2 p.K_pos
  constructor
  · intro h
    have hm : p.midpoint = Real.sqrt p.K := by
      simpa using (div_eq_iff hk.ne').mp h
    rw [p.interior_iff, hm]
    constructor
    · rintro ⟨_, hb, hq⟩
      have heq : (H - Real.sqrt p.K) ^ 2 = 0 := by nlinarith only [p.sK, hq]
      have hH : H = Real.sqrt p.K := sub_eq_zero.mp (pow_eq_zero heq)
      exact ⟨hH ▸ hb, hH⟩
    · rintro ⟨hb, rfl⟩
      exact ⟨hk, hb, by nlinarith only [p.sK]⟩
  · intro h hi
    obtain ⟨hH, _, hq⟩ := (p.interior_iff B H).mp hi
    have hm : p.midpoint < Real.sqrt p.K := by simpa using (div_lt_iff₀ hk).mp h
    nlinarith [sq_nonneg (H - Real.sqrt p.K), mul_lt_mul_of_pos_right hm hH, p.sK]

/-- With `α = 0`, the strict two-equilibrium threshold is exactly
`r > 2 dh exp(db τ) √K`; at `dh = r exp(-db τ)/(2 √K)` the unique interior pair is
`(r (1 - exp(-db τ))/(2 db), √K)`.
Sources: Chen et al., arXiv:2003.09796, Theorems 3.3–3.4 (equilibrium coordinates only). -/
theorem unregulated_threshold (p : Parameters) (ha : p.α = 0) :
    (1 < p.threshold ↔ 2 * p.dh * Real.exp (p.db * p.τ) * Real.sqrt p.K < p.r) ∧
    (p.dh = p.r * p.survival / (2 * Real.sqrt p.K) → ∀ B H, p.Interior B H ↔
      B = p.r * (1 - p.survival) / (2 * p.db) ∧ H = Real.sqrt p.K) := by
  have hk := Real.sqrt_pos.2 p.K_pos
  have hE := Real.exp_pos (p.db * p.τ)
  constructor
  · unfold threshold midpoint survival
    rw [ha, zero_mul, sub_zero, Real.exp_neg]
    rw [lt_div_iff₀ hk, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_div_iff₀ p.dh_pos,
      ← div_eq_mul_inv, lt_div_iff₀ hE]
    ring_nf
  · intro h B H
    have h' := (eq_div_iff (by positivity : 2 * Real.sqrt p.K ≠ 0)).mp h
    have ht : p.threshold = 1 := by
      unfold threshold midpoint
      rw [ha, zero_mul, sub_zero]
      field_simp [p.dh_pos.ne', hk.ne']
      linarith
    rw [(p.critical_and_subcritical B H).1 ht]
    have hb : p.ratio * Real.sqrt p.K = p.r * (1 - p.survival) / (2 * p.db) := by
      unfold ratio
      field_simp [p.db_pos.ne']
      linear_combination (Real.exp (p.db * p.τ) - 1) * h' + p.r * p.inv_surv
    rw [hb]

/-- At a nonnegative brood count and adult count, maturation flux is at most
`r exp(-db τ)/(2 √K)` times the adult count. This bound is attained at `B = 0, H = √K`.
Sources: Chen et al., arXiv:2003.09796, proof of Theorem 3.2; sharpness derived here. -/
theorem recruitment_bound (p : Parameters) {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H) :
    p.survival * p.recruitment B H ≤ p.r * p.survival / (2 * Real.sqrt p.K) * H ∧
    p.survival * p.recruitment 0 (Real.sqrt p.K) =
      p.r * p.survival / (2 * Real.sqrt p.K) * Real.sqrt p.K := by
  have hk := Real.sqrt_pos.2 p.K_pos
  have hD := p.den_pos hb H
  constructor
  · unfold recruitment
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hD (by positivity)]
    have hs : 2 * Real.sqrt p.K * H ≤ p.K + H ^ 2 + p.α * B := by
      nlinarith [p.sK, sq_nonneg (H - Real.sqrt p.K), mul_nonneg p.α_nonneg hb]
    have := mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg p.r_pos.le p.surv_pos.le) hh)
    linarith only [this]
  · unfold recruitment
    rw [p.sK, mul_zero, add_zero]
    field_simp [p.K_pos.ne', hk.ne']
    nlinarith only [p.sK, congrArg (fun x : ℝ => p.r * p.survival * x) p.sK]

/-- Without brood regulation, at an interior equilibrium with adult abundance `H`, the delayed
linearized recruitment gain is `exp(-db τ) 2 r K H / (K + H²)² = 2 K dh / (K + H²)`.
Above `Θ = 1` this gain is greater than mortality `dh` on the lower branch and less on the upper.
Sources: Chen et al., arXiv:2003.09796, proof of Theorem 3.3. -/
theorem stability_inequalities (p : Parameters) (ha : p.α = 0) (ht : 1 < p.threshold) :
    (∀ B H, p.Interior B H → p.survival * (2 * p.r * p.K * H / (p.K + H ^ 2) ^ 2) =
      2 * p.K * p.dh / (p.K + H ^ 2)) ∧
    p.dh < 2 * p.K * p.dh / (p.K + p.lower ^ 2) ∧
    2 * p.K * p.dh / (p.K + p.upper ^ 2) < p.dh := by
  obtain ⟨hpos, hlo, hhi, _, _⟩ := p.two_equilibria ht
  have hden (H : ℝ) : 0 < p.K + H ^ 2 := by linarith [p.K_pos, sq_nonneg H]
  refine ⟨?_, (lt_div_iff₀ (hden _)).2 ?_, (div_lt_iff₀ (hden _)).2 ?_⟩
  · intro B H hi
    obtain ⟨_, _, hq⟩ := (p.interior_iff B H).mp hi
    unfold midpoint at hq
    rw [ha, zero_mul, sub_zero] at hq
    field_simp [p.dh_pos.ne'] at hq
    field_simp [(hden H).ne']
    linear_combination -2 * p.K * hq
  · have hs : p.lower ^ 2 < p.K := by nlinarith [sq_lt_sq' (by linarith [Real.sqrt_pos.2 p.K_pos]) hlo, p.sK]
    nlinarith [mul_lt_mul_of_pos_right hs p.dh_pos]
  · have hs : p.K < p.upper ^ 2 := by nlinarith [sq_lt_sq' (by linarith [Real.sqrt_pos.2 p.K_pos]) hhi, p.sK]
    nlinarith [mul_lt_mul_of_pos_right hs p.dh_pos]

end Parameters
end Domains.Biology.DelayedHoneyBee
