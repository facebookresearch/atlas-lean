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
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.ODE.DelayInstability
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
arXiv:2003.09796v1, https://doi.org/10.48550/arXiv.2003.09796, model (1), §3 and Appendix.
-/

@[expose] public section

namespace Domains.Biology.DelayedHoneyBee

open Set MeasureTheory

/-- Parameters of the constant-rate brood–adult model.
The egg-laying rate `r`, half-saturation parameter `K`, death rates `db, dh` and delay `τ`
are strictly positive; brood regulation `α` is nonnegative.
Sources: Chen et al., arXiv:2003.09796v1, model (1) and Table 1. -/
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

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, equation (1). -/
noncomputable def survival (p : Parameters) : ℝ := Real.exp (-(p.db * p.τ))

/-- Brood recruitment `r H² / (K + H² + α B)` for real brood `B` and adult `H`. The denominator
is positive in the biological quadrant (`K > 0`, `α ≥ 0`); outside it Lean division is total.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, equation (1). -/
noncomputable def recruitment (p : Parameters) (B H : ℝ) : ℝ :=
  p.r * H ^ 2 / (p.K + H ^ 2 + p.α * B)

/-- For present brood/adults `B,H` and their values `Bd,Hd` one delay ago, the two rates are
`(Φ(B,H) - db B - S Φ(Bd,Hd), S Φ(Bd,Hd) - dh H)`, with `S = exp (-(db * τ))`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, equation (1). -/
noncomputable def rates (p : Parameters) (B H Bd Hd : ℝ) : ℝ × ℝ :=
  (p.recruitment B H - p.db * B - p.survival * p.recruitment Bd Hd,
    p.survival * p.recruitment Bd Hd - p.dh * H)

/-- A compatible solution of model (1): `B,H` are continuous on `[-τ,∞)`, nonnegative on
`[-τ,0]`, `B(0) = ∫₋τ⁰ exp(db s) Φ(B(s),H(s)) ds`, and for every `t ≥ 0` their right
derivatives equal the two model rates at the present state and the state at `t - τ`.
No sign condition is imposed at positive times.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, equation (1) and Theorem 3.1. -/
structure IsSolution (p : Parameters) (B H : ℝ → ℝ) : Prop where
  brood_cont : ContinuousOn B (Ici (-p.τ))
  adult_cont : ContinuousOn H (Ici (-p.τ))
  history : ∀ s ∈ Icc (-p.τ) 0, 0 ≤ B s ∧ 0 ≤ H s
  compatible : B 0 = ∫ s in (-p.τ)..0, Real.exp (p.db * s) * p.recruitment (B s) (H s)
  derivatives : ∀ t, 0 ≤ t →
    let v := p.rates (B t) (H t) (B (t - p.τ)) (H (t - p.τ))
    HasDerivWithinAt B v.1 (Ici t) t ∧ HasDerivWithinAt H v.2 (Ici t) t

/-- A pair of initial brood/adult histories on `[-τ,0]` is compatible when both coordinates
are continuous and nonnegative there and their weighted recruitment integral gives `B₀(0)`.
Values of the two functions outside the history interval are unrestricted and never used.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, initial condition following equation (1), Theorem 3.1. -/
structure CompatibleHistory (p : Parameters) (B₀ H₀ : ℝ → ℝ) : Prop where
  brood_cont : ContinuousOn B₀ (Icc (-p.τ) 0)
  adult_cont : ContinuousOn H₀ (Icc (-p.τ) 0)
  nonneg : ∀ s ∈ Icc (-p.τ) 0, 0 ≤ B₀ s ∧ 0 ≤ H₀ s
  brood_zero : B₀ 0 = ∫ s in (-p.τ)..0, Real.exp (p.db * s) * p.recruitment (B₀ s) (H₀ s)

/-- An interior equilibrium is a strictly positive brood/adult pair at which both rates vanish
when the past state equals the present one.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, equations (4)–(5). -/
def Interior (p : Parameters) (B H : ℝ) : Prop :=
  0 < B ∧ 0 < H ∧ p.rates B H B H = (0, 0)

/-- The brood-to-adult equilibrium ratio `dh (exp (db τ) - 1) / db`, for positive death rates
and maturation delay.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1 (the pair displayed there). -/
noncomputable def ratio (p : Parameters) : ℝ := p.dh * (Real.exp (p.db * p.τ) - 1) / p.db

/-- Half the coefficient of `H` on the right of the equilibrium equation `H² + K = 2 m H`:
`m = (r exp (-(db τ)) / dh - α dh (exp (db τ) - 1) / db) / 2`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: derived from Chen et al., arXiv:2003.09796v1, equation (7). -/
noncomputable def midpoint (p : Parameters) : ℝ :=
  (p.r * p.survival / p.dh - p.α * p.ratio) / 2

/-- The dimensionless threshold `Θ = midpoint / √K`, for `K > 0`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1. -/
noncomputable def threshold (p : Parameters) : ℝ := p.midpoint / Real.sqrt p.K

/-- Lower candidate adult abundance `m - √(m² - K)`; it is a positive equilibrium adult
abundance when `m ≥ √K`. The formula uses the total real square root.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1 and equation (7). -/
noncomputable def lower (p : Parameters) : ℝ := p.midpoint - Real.sqrt (p.midpoint ^ 2 - p.K)

/-- Upper candidate adult abundance `m + √(m² - K)`; it is a positive equilibrium adult
abundance when `m ≥ √K`. The formula uses the total real square root.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1 and equation (7). -/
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

/-- In the original parameters the dimensionless threshold is
`Θ = (db r - α dh² E (E - 1)) / (2 dh db E √K)`, where `E = exp(db τ)`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1. -/
theorem threshold_formula (p : Parameters) : p.threshold =
    (p.db * p.r - p.α * p.dh ^ 2 * Real.exp (p.db * p.τ) * (Real.exp (p.db * p.τ) - 1)) /
      (2 * p.dh * p.db * Real.exp (p.db * p.τ) * Real.sqrt p.K) := by
  unfold threshold midpoint survival ratio
  rw [Real.exp_neg]
  field_simp [p.db_pos.ne', p.dh_pos.ne', (Real.sqrt_pos.2 p.K_pos).ne']

/-- The zero brood/adult pair always has both rates zero on its constant history.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.2. -/
theorem extinction_equilibrium (p : Parameters) : p.rates 0 0 0 0 = (0, 0) := by
  simp [rates, recruitment]

/-- For any real `B,H`, the pair is an interior equilibrium if and only if `H > 0`,
`B = dh (exp (db τ) - 1) H / db`, and `H² + K = 2 midpoint H`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `B,H` are arbitrary real coordinates.
Sources: Chen et al., arXiv:2003.09796v1, equations (4)–(7) and Proposition 3.1. -/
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
    have hbal := sub_eq_zero.mp ha
    rw [recruitment, ← mul_div_assoc, div_eq_iff hden] at hbal
    rw [hm, sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff p.dh_pos.ne']
    apply mul_right_cancel₀ hH.ne'
    rw [hratio] at hbal
    linear_combination -hbal
  · rintro ⟨hH, rfl, hq⟩
    have hB := mul_pos p.ratio_pos hH
    have hf : p.survival * p.recruitment (p.ratio * H) H = p.dh * H := by
      rw [hm, sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff p.dh_pos.ne'] at hq
      rw [recruitment, ← mul_div_assoc, div_eq_iff (p.den_pos hB.le H).ne']
      linear_combination -H * hq
    refine ⟨hB, hH, Prod.ext ?_ ?_⟩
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
  have he : (H - p.lower) * (H - p.upper) = H ^ 2 + p.K - 2 * p.midpoint * H := by
    unfold lower upper
    nlinarith only [hd']
  rw [← sub_eq_zero (a := H ^ 2 + p.K), ← he, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- If `Θ > 1`, the two interior equilibria are exactly `(ratio L,L)` and `(ratio U,U)`
with `L = midpoint - √(midpoint² - K)` and `U = midpoint + √(midpoint² - K)`;
`0 < L < √K < U` and `L U = K`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `Θ > 1`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1 and proof of Theorem 3.3. -/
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

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: The critical alternative assumes `Θ = 1`; the subcritical alternative assumes `Θ < 1`.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1; the subcritical exclusion follows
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
      have hH : H = Real.sqrt p.K := sub_eq_zero.mp
        ((mul_eq_zero.mp (by simpa only [pow_two] using heq)).elim id id)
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

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `α = 0`.
Hypothesis: For the coordinate identity, `dh = r exp(-db τ)/(2 √K)`.
Sources: Chen et al., arXiv:2003.09796v1, Theorems 3.3–3.4 (equilibrium coordinates only). -/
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

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `B ≥ 0` and `H ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, proof of Theorem 3.2; sharpness derived here. -/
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

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `α = 0` and `Θ > 1`.
Hypothesis: For the gain identity, `(B,H)` is an interior equilibrium.
Sources: Chen et al., arXiv:2003.09796v1, proof of Theorem 3.3. -/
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
    linear_combination -p.K * hq
  · have hs : p.lower ^ 2 < p.K := by
      nlinarith [sq_lt_sq' (by linarith [Real.sqrt_pos.2 p.K_pos]) hlo, p.sK]
    nlinarith [mul_lt_mul_of_pos_right hs p.dh_pos]
  · have hs : p.K < p.upper ^ 2 := by
      nlinarith [sq_lt_sq' (by linarith [Real.sqrt_pos.2 p.K_pos]) hhi, p.sK]
    nlinarith [mul_lt_mul_of_pos_right hs p.dh_pos]

/-- When `α = 0` and `Θ > 1`, the adult characteristic equation
`z + dh = g(H) exp(-z τ)`, where `g(H) = 2 K dh/(K + H²)`, has a positive real root at the
lower equilibrium; at the upper equilibrium every complex root has negative real part.
The brood factor contributes only `-db`. This statement concerns the adult factor.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `α = 0` and `Θ > 1`.
Sources: Chen et al., arXiv:2003.09796v1, proof of Theorem 3.3. -/
theorem characteristic_roots (p : Parameters) (ha : p.α = 0) (ht : 1 < p.threshold) :
    let gain (H : ℝ) := 2 * p.K * p.dh / (p.K + H ^ 2)
    (∃ s : ℝ, 0 < s ∧ s + p.dh = gain p.lower * Real.exp (-(s * p.τ))) ∧
      ∀ z : ℂ, z + p.dh = (gain p.upper : ℂ) * Complex.exp (-(z * p.τ)) → z.re < 0 := by
  dsimp only
  obtain ⟨_, hlo, hhi⟩ := p.stability_inequalities ha ht
  constructor
  · obtain ⟨s, hs, heq⟩ := MathlibExt.Analysis.ODE.DelayInstability.exists_pos_root_of_add_pos
      (a := -p.dh) (b := 2 * p.K * p.dh / (p.K + p.lower ^ 2)) p.τ_pos.le (by linarith)
    refine ⟨s, hs, ?_⟩
    rw [show -(s * p.τ) = -p.τ * s by ring]
    linarith
  · intro z hz
    have hgain : 0 < 2 * p.K * p.dh / (p.K + p.upper ^ 2) :=
      div_pos (mul_pos (mul_pos (by norm_num) p.K_pos) p.dh_pos)
        (add_pos_of_pos_of_nonneg p.K_pos (sq_nonneg _))
    apply MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.re_neg_of_eq_zero p.τ_pos.le
      (by rwa [abs_of_pos hgain] : |2 * p.K * p.dh / (p.K + p.upper ^ 2)| < p.dh)
    exact sub_eq_zero.mpr hz

/-- If both rates vanish at a nonnegative pair `(B,H)`, its constant history and continuation
solve the delay equations, including the cohort integral at time zero.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `B,H ≥ 0` and both rates vanish at this constant state.
Sources: derived from Chen et al., arXiv:2003.09796v1, equations (1) and (4)–(5). -/
theorem constant_solution (p : Parameters) {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hz : p.rates B H B H = (0, 0)) : p.IsSolution (fun _ => B) (fun _ => H) := by
  have hrate := congrArg Prod.fst hz
  change p.recruitment B H - p.db * B - p.survival * p.recruitment B H = 0 at hrate
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ => ⟨hb, hh⟩, ?_, ?_⟩
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left
      Real.exp p.db_pos.ne', integral_exp, mul_zero, Real.exp_zero, mul_neg, ← survival]
    change B = p.db⁻¹ * (1 - p.survival) * p.recruitment B H
    apply mul_right_cancel₀ p.db_pos.ne'
    field_simp [p.db_pos.ne']
    linarith
  · intro t _
    dsimp only
    rw [hz]
    exact ⟨hasDerivWithinAt_const t _ B, hasDerivWithinAt_const t _ H⟩

-- Convexity of exp compares the brood-to-adult ratio at different brood mortalities.
private theorem ratio_le (p q : Parameters) (ht : q.τ = p.τ) (hb : q.db ≤ p.db)
    (hh : q.dh ≤ p.dh) : q.ratio ≤ p.ratio := by
  have hq := mul_pos q.db_pos p.τ_pos
  have hp := mul_pos p.db_pos p.τ_pos
  have hsec := convexOn_exp.secant_mono (a := 0) (x := q.db * p.τ) (y := p.db * p.τ)
    (mem_univ _) (mem_univ _) (mem_univ _) hq.ne' hp.ne' (mul_le_mul_of_nonneg_right hb p.τ_pos.le)
  simp only [Real.exp_zero, sub_zero] at hsec
  have hfrac : (Real.exp (q.db * p.τ) - 1) / q.db ≤ (Real.exp (p.db * p.τ) - 1) / p.db := by
    apply (div_le_div_iff₀ q.db_pos p.db_pos).2
    apply (mul_le_mul_iff_left₀ p.τ_pos).mp
    convert (div_le_div_iff₀ hq hp).mp hsec using 1 <;> ring
  rw [ratio, ratio, ht, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul hh hfrac
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp_iff.mpr hq.le)) q.db_pos.le) p.dh_pos.le

/-- Compare two colonies at the same delay. Suppose `p` is supercritical, `q.r ≥ p.r`, and
`q.K ≤ p.K`, `q.α ≤ p.α`, `q.db ≤ p.db`, `q.dh ≤ p.dh`, with at least one strict improvement.
Then `q` is also supercritical. Its lower equilibrium has a strictly smaller adult coordinate
and its upper equilibrium a strictly larger adult coordinate. Each one-parameter comparison
follows by keeping the others fixed.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: The delays agree and the first colony is supercritical.
Hypothesis: `rₚ ≤ r_q`, `K_q ≤ Kₚ`, `α_q ≤ αₚ`, `db_q ≤ dbₚ`, `dh_q ≤ dhₚ`; one is strict.
Sources: Chen et al., arXiv:2003.09796v1, Proposition 3.1; the simultaneous comparison, including
positive brood regulation when varying the death rates, is derived here from equation (7). -/
theorem equilibrium_comparison (p q : Parameters) (hp : 1 < p.threshold) (ht : q.τ = p.τ)
    (hr : p.r ≤ q.r) (hK : q.K ≤ p.K) (ha : q.α ≤ p.α) (hb : q.db ≤ p.db) (hh : q.dh ≤ p.dh)
    (hne : p.r < q.r ∨ q.K < p.K ∨ q.α < p.α ∨ q.db < p.db ∨ q.dh < p.dh) :
    1 < q.threshold ∧ q.lower < p.lower ∧ p.upper < q.upper := by
  have hsurv : p.survival ≤ q.survival := by
    rw [survival, survival, ht, Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb p.τ_pos.le)
  have hnum := mul_le_mul hr hsurv p.surv_pos.le q.r_pos.le
  have hqnum := mul_pos q.r_pos q.surv_pos
  have h₁ := div_le_div₀ hqnum.le hnum q.dh_pos hh
  have hrat := p.ratio_le q ht hb hh
  have h₂ := mul_le_mul ha hrat q.ratio_pos.le p.α_nonneg
  have hm : p.midpoint ≤ q.midpoint := by unfold midpoint; linarith
  have hstrict : p.midpoint < q.midpoint ∨ q.K < p.K := by
    rcases hne with hr' | hk' | ha' | hb' | hh'
    · have hn := mul_lt_mul_of_pos_right hr' p.surv_pos
      have hs := mul_le_mul_of_nonneg_left hsurv q.r_pos.le
      have := div_lt_div₀ (hn.trans_le hs) hh hqnum.le q.dh_pos
      left; unfold midpoint; linarith
    · exact Or.inr hk'
    · have hn := mul_lt_mul_of_pos_right ha' q.ratio_pos
      have hs := mul_le_mul_of_nonneg_left hrat p.α_nonneg
      left; unfold midpoint; linarith
    · have hS : p.survival < q.survival := by
        rw [survival, survival, ht, Real.exp_lt_exp]
        exact neg_lt_neg (mul_lt_mul_of_pos_right hb' p.τ_pos)
      have hn := mul_lt_mul_of_pos_left hS p.r_pos
      have hs := mul_le_mul_of_nonneg_right hr q.surv_pos.le
      have := div_lt_div₀ (hn.trans_le hs) hh hqnum.le q.dh_pos
      left; unfold midpoint; linarith
    · have := div_lt_div₀' hnum hh' hqnum q.dh_pos
      left; unfold midpoint; linarith
  have hq : 1 < q.threshold := (lt_div_iff₀ (Real.sqrt_pos.2 q.K_pos)).2 (by
    simpa only [one_mul] using (Real.sqrt_le_sqrt hK).trans_lt ((p.midpoint_gt hp).trans_le hm))
  obtain ⟨hp₀, hpl, hpu, hpProd, _⟩ := p.two_equilibria hp
  obtain ⟨_, hql, hqu, hqProd, _⟩ := q.two_equilibria hq
  have sum (z : Parameters) : z.lower + z.upper = 2 * z.midpoint := by unfold lower upper; ring
  have inside (x : ℝ) (hx : 0 < x) (hxq : x ^ 2 + p.K = 2 * p.midpoint * x) :
      q.lower < x ∧ x < q.upper := by
    have hlt : x ^ 2 + q.K < 2 * q.midpoint * x := by
      rcases hstrict with hs | hs
      · linarith [mul_lt_mul_of_pos_right hs hx]
      · linarith [mul_le_mul_of_nonneg_right hm hx.le]
    have hneg : (x - q.lower) * (x - q.upper) < 0 := by
      nlinarith only [hlt, hqProd, congrArg (fun a : ℝ => a * x) (sum q)]
    rcases mul_neg_iff.mp hneg with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exfalso; linarith [h.1, h.2]
  obtain ⟨_, _, hs⟩ := p.roots (p.midpoint_gt hp).le
  exact ⟨hq, (inside _ hp₀ ((hs _).2 (Or.inl rfl))).1,
    (inside _ ((Real.sqrt_pos.2 p.K_pos).trans hpu) ((hs _).2 (Or.inr rfl))).2⟩

-- Integrating the weighted brood equation cancels the two translated recruitment integrals.
private theorem brood_nonneg_of_flux (p : Parameters) {B f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hB : ContinuousOn B (Icc (-p.τ) t)) (hc : ContinuousOn f (Icc (-p.τ) t))
    (hn : ∀ s ∈ Icc (-p.τ) t, 0 ≤ f s)
    (init : B 0 = ∫ s in (-p.τ)..0, Real.exp (p.db * s) * f s)
    (derivB : ∀ s ∈ Ioo 0 t, HasDerivWithinAt B
      (f s - p.db * B s - p.survival * f (s - p.τ)) (Ici s) s) : 0 ≤ B t := by
  let F (s : ℝ) := Real.exp (p.db * s) * f s
  have hF : ContinuousOn F (Icc (-p.τ) t) :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (p.db * s))).continuousOn.mul hc
  have hI {a b : ℝ} (ha : a ∈ Icc (-p.τ) t) (hb : b ∈ Icc (-p.τ) t) :
      IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable (μ := volume)
    exact hF.mono (Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2))
  have htau := p.τ_pos.le
  have hz : (0 : ℝ) ∈ Icc (-p.τ) t := ⟨by linarith, ht⟩
  have he : t ∈ Icc (-p.τ) t := ⟨hz.1.trans ht, le_rfl⟩
  have hl : -p.τ ∈ Icc (-p.τ) t := ⟨le_rfl, he.1⟩
  have hdly : t - p.τ ∈ Icc (-p.τ) t := ⟨by linarith, by linarith⟩
  have hshift : ContinuousOn (fun s => F (s - p.τ)) (Icc 0 t) :=
    hF.comp (continuous_id.sub continuous_const).continuousOn
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hFTC : (∫ s in (0 : ℝ)..t, F s - F (s - p.τ)) =
      Real.exp (p.db * t) * B t - B 0 := by
    have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun s => Real.exp (p.db * s) * B s) (f' := fun s => F s - F (s - p.τ)) ht
      ((by fun_prop : Continuous (fun s : ℝ => Real.exp (p.db * s))).continuousOn.mul
        (hB.mono (Icc_subset_Icc hz.1 le_rfl)))
    apply (key ?_ ((hI hz he).sub (hshift.intervalIntegrable_of_Icc ht))).trans
    · simp
    · intro s hs
      have der := ((((hasDerivAt_id s).const_mul p.db).exp.hasDerivWithinAt).mul
        (derivB s hs)).mono Ioi_subset_Ici_self
      have shift : Real.exp (p.db * (s - p.τ)) = Real.exp (p.db * s) * p.survival := by
        rw [survival, ← Real.exp_add]; congr 1; ring
      apply der.congr_deriv
      dsimp [F]
      rw [shift]
      ring
  rw [intervalIntegral.integral_sub (hI hz he) (hshift.intervalIntegrable_of_Icc ht),
    intervalIntegral.integral_comp_sub_right, zero_sub] at hFTC
  have join₁ := intervalIntegral.integral_add_adjacent_intervals (hI hl hz) (hI hz he)
  have join₂ := intervalIntegral.integral_add_adjacent_intervals (hI hl hdly) (hI hdly he)
  change B 0 = ∫ s in (-p.τ)..0, F s at init
  have nonneg : 0 ≤ ∫ s in (t - p.τ)..t, F s := by
    apply intervalIntegral.integral_nonneg hdly.2
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le (hn s ⟨hdly.1.trans hs.1, hs.2⟩)
  exact nonneg_of_mul_nonneg_right (by linarith only [nonneg, init, join₁, join₂, hFTC] :
    0 ≤ Real.exp (p.db * t) * B t) (Real.exp_pos _)

private theorem brood_nonneg_on (p : Parameters) {B H : ℝ → ℝ} (h : p.IsSolution B H)
    {t : ℝ} (ht : 0 ≤ t) (hd : ∀ s ∈ Icc (-p.τ) t, 0 < p.K + H s ^ 2 + p.α * B s) :
    0 ≤ B t := by
  have hB : ContinuousOn B (Icc (-p.τ) t) := h.brood_cont.mono Icc_subset_Ici_self
  have hH : ContinuousOn H (Icc (-p.τ) t) := h.adult_cont.mono Icc_subset_Ici_self
  apply p.brood_nonneg_of_flux (f := fun s => p.recruitment (B s) (H s)) ht hB _ _ h.compatible
    (fun s hs => (h.derivatives s hs.1.le).1)
  · exact (continuousOn_const.mul (hH.pow 2)).div
      ((continuousOn_const.add (hH.pow 2)).add (continuousOn_const.mul hB))
      (fun s hs => (hd s hs).ne')
  · exact fun s hs => div_nonneg (mul_nonneg p.r_pos.le (sq_nonneg _)) (hd s hs).le

/-- For positive `r,K,db,dh,τ` and nonnegative `α`, every solution with compatible nonnegative
continuous history on `[-τ,0]` has nonnegative brood and adult counts for every `t ≥ -τ`.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: The solution has compatible nonnegative continuous history, and `t ≥ -τ`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.1; integrating equation (1) gives the
cohort integral over `[t-τ,t]`, with its integration constant fixed by compatibility. -/
theorem nonnegative (p : Parameters) {B H : ℝ → ℝ} (h : p.IsSolution B H) {t : ℝ}
    (ht : -p.τ ≤ t) :
    0 ≤ B t ∧ 0 ≤ H t := by
  rcases le_or_gt t 0 with hhist | hpos
  · exact h.history t ⟨ht, hhist⟩
  let D (s : ℝ) := p.K + H s ^ 2 + p.α * B s
  have hc : ContinuousOn D (Ici (-p.τ)) :=
    (continuousOn_const.add (h.adult_cont.pow 2)).add (continuousOn_const.mul h.brood_cont)
  have hτ := p.τ_pos.le
  have hhist (s : ℝ) (hs : s ∈ Icc (-p.τ) 0) : p.K ≤ D s := by
    dsimp [D]
    linarith [sq_nonneg (H s), mul_nonneg p.α_nonneg (h.history s hs).1]
  have hzero := hhist 0 ⟨by linarith, le_rfl⟩
  have hn (s : ℝ) (hs : s ∈ Icc (-p.τ) t) : 0 < D s := by
    by_contra! hneg
    have hspos : 0 < s := lt_of_not_ge fun hle =>
      (p.K_pos.trans_le (hhist s ⟨hs.1, hle⟩)).not_ge hneg
    have hc' : ContinuousOn D (Icc 0 s) := hc.mono fun _ hx => (neg_nonpos.mpr hτ).trans hx.1
    let A := Icc (0 : ℝ) s ∩ D ⁻¹' {p.K / 2}
    have hnA : A.Nonempty := by
      obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' hspos.le hc'
        (show p.K / 2 ∈ Icc (D s) (D 0) from ⟨by linarith [p.K_pos], by linarith [p.K_pos]⟩)
      exact ⟨u, hu, heq⟩
    have hcomp : IsCompact A := isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u, hu, hleast⟩ := hcomp.exists_isLeast hnA
    have hueq : D u = p.K / 2 := hu.2
    have hbu := brood_nonneg_on p h hu.1.1 (fun v hv => by
      change 0 < D v
      rcases le_or_gt v 0 with hv0 | hv0
      · exact p.K_pos.trans_le (hhist v ⟨hv.1, hv0⟩)
      by_contra! hbad
      obtain ⟨w, hw, hval⟩ := intermediate_value_Icc' hv0.le
        (hc'.mono (Icc_subset_Icc le_rfl (hv.2.trans hu.1.2)))
        (show p.K / 2 ∈ Icc (D v) (D 0) from ⟨by linarith [p.K_pos], by linarith [p.K_pos]⟩)
      have huw : u ≤ w := hleast ⟨⟨hw.1, hw.2.trans (hv.2.trans hu.1.2)⟩, hval⟩
      have heq : v = u := le_antisymm hv.2 (huw.trans hw.2)
      rw [heq, hueq] at hbad
      linarith [p.K_pos])
    dsimp [D] at hueq
    linarith [p.K_pos, sq_nonneg (H u), mul_nonneg p.α_nonneg hbu]
  refine ⟨brood_nonneg_on p h hpos.le hn, ?_⟩
  apply MathlibExt.Analysis.ODE.DiscreteDelay.nonneg_of_hasDerivWithinAt_eq_mul_add
    (c := fun _ => -p.dh) (A := fun s => p.survival * p.recruitment (B (s - p.τ)) (H (s - p.τ)))
    (t₀ := 0) (t₁ := t) continuous_const
    (h.adult_cont.mono fun _ hs => (neg_nonpos.mpr hτ).trans hs.1)
    _ _ (h.history 0 ⟨by linarith, le_rfl⟩).2 t ⟨hpos.le, le_rfl⟩
  · intro s hs
    convert (h.derivatives s hs.1).2 using 1
    dsimp [rates]; ring
  · intro s hs
    exact mul_nonneg p.surv_pos.le (div_nonneg (mul_nonneg p.r_pos.le (sq_nonneg _))
      (hn (s - p.τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩).le)

/-- For positive `r,K,db,dh,τ` and `α ≥ 0`, a solution with compatible nonnegative continuous
history satisfies `B(t)+H(t) ≤ r/d + max (B(0)+H(0)-r/d) 0 * exp(-d t)` at every `t ≥ 0`,
where `d = min db dh`. In particular both nonnegative populations are bounded forward in time.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: The solution has compatible nonnegative continuous history, and `t ≥ 0`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.1, differential inequality for `V=B+H`;
the finite-time comparison estimate is derived here. -/
theorem bounded (p : Parameters) {B H : ℝ → ℝ} (h : p.IsSolution B H) {t : ℝ} (ht : 0 ≤ t) :
    let d := min p.db p.dh
    B t + H t ≤ p.r / d + max (B 0 + H 0 - p.r / d) 0 * Real.exp (-(d * t)) := by
  let d := min p.db p.dh
  have hτ := p.τ_pos.le
  have rate (s : ℝ) (hs : 0 ≤ s) := h.derivatives s hs
  have cmp := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
    (f := fun s => B s + H s) (t₀ := 0) (K := p.r) (k := d) (lt_min p.db_pos p.dh_pos)
    ((h.brood_cont.add h.adult_cont).mono (Ici_subset_Ici.2 (by linarith)))
    (fun s hs => (rate s hs).1.add (rate s hs).2) (fun s hs => by
      obtain ⟨hb, hh⟩ := p.nonnegative h (t := s) (by linarith)
      have hf : p.recruitment (B s) (H s) ≤ p.r := by
        apply (div_le_iff₀ (p.den_pos hb _)).2
        nlinarith [mul_nonneg p.r_pos.le (add_nonneg p.K_pos.le (mul_nonneg p.α_nonneg hb))]
      dsimp [rates]
      linarith [mul_le_mul_of_nonneg_right (min_le_left p.db p.dh) hb,
        mul_le_mul_of_nonneg_right (min_le_right p.db p.dh) hh]) ht
  simpa only [sub_zero] using cmp

open Filter Topology MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

/-- If adult mortality strictly exceeds `c = r exp(-db τ)/(2 √K)`, both components of every
solution with compatible nonnegative continuous history converge to zero. All model parameters
except `α ≥ 0` are positive. This is global attraction, not just exclusion of positive equilibria.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: The solution has compatible nonnegative continuous history.
Hypothesis: `r exp(-db τ)/(2 √K) < dh`.
Sources: Chen et al., arXiv:2003.09796v1, Theorem 3.2, global extinction clause. -/
theorem global_extinction (p : Parameters) {B H : ℝ → ℝ} (h : p.IsSolution B H)
    (hcrit : p.r * p.survival / (2 * Real.sqrt p.K) < p.dh) :
    Tendsto (fun t => (B t, H t)) atTop (𝓝 (0, 0)) := by
  let c := p.r * p.survival / (2 * Real.sqrt p.K)
  have hc : 0 < c := div_pos (mul_pos p.r_pos p.surv_pos)
    (mul_pos (by norm_num) (Real.sqrt_pos.2 p.K_pos))
  have hc' : c < p.dh := hcrit
  let d := min p.db p.dh
  have hd : 0 < d := lt_min p.db_pos p.dh_pos
  have hτ := p.τ_pos.le
  have sign (s : ℝ) (hs : -p.τ ≤ s) := p.nonnegative h hs
  have nnH : ∀ᶠ s in atTop, 0 ≤ H s := (eventually_ge_atTop (-p.τ)).mono fun s hs => (sign s hs).2
  have hbound : IsBoundedUnder (· ≤ ·) atTop H := by
    refine ⟨p.r / d + max (B 0 + H 0 - p.r / d) 0, ?_⟩
    change ∀ᶠ t in atTop, H t ≤ p.r / d + max (B 0 + H 0 - p.r / d) 0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hV := p.bounded h ht
    have hB := (sign t ((neg_nonpos.mpr hτ).trans ht)).1
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le ht))
    have hM := le_max_right (B 0 + H 0 - p.r / d) 0
    change B t + H t ≤ p.r / d + _ * Real.exp (-(d * t)) at hV
    change H t ≤ _
    nlinarith only [hV, hB, mul_le_mul_of_nonneg_left he hM]
  let L := limsup H atTop
  have hL : 0 ≤ L := le_limsup_of_le hbound fun _ hh =>
    let ⟨_, h₀, h₁⟩ := (nnH.and hh).exists; h₀.trans h₁
  have cap (s : ℝ) (hs : -p.τ ≤ s) : p.survival * p.recruitment (B s) (H s) ≤ c * H s :=
    (p.recruitment_bound (sign s hs).1 (sign s hs).2).1
  have hforce (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop,
      p.survival * p.recruitment (B (t - p.τ)) (H (t - p.τ)) ≤ c * L + ε := by
    have hu := eventually_lt_add_pos_of_limsup_le hbound (le_rfl : limsup H atTop ≤ L)
      (div_pos hε hc)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hu
    filter_upwards [eventually_ge_atTop (max T (-p.τ) + p.τ)] with t ht
    have hh := hT (t - p.τ) (by linarith [le_max_left T (-p.τ)])
    have hF := cap (t - p.τ) (by linarith [le_max_right T (-p.τ)])
    have hε' := div_mul_cancel₀ ε hc.ne'
    nlinarith only [hF, mul_lt_mul_of_pos_left hh hc, hε']
  have hlim : L ≤ c * L / p.dh := by
    apply (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop nnH) hbound).2
    intro z hz
    have hh := eventually_le_of_hasDerivWithinAt_le
      (t₀ := 0) p.dh_pos (h.adult_cont.mono (Ici_subset_Ici.2 (neg_nonpos.mpr hτ)))
      (fun s hs => (h.derivatives s hs).2) hforce (fun _ _ => le_rfl) (sub_pos.mpr hz)
    exact hh.mono fun _ hs => by linarith
  have hL0 : L = 0 := by
    have hmul := (le_div_iff₀ p.dh_pos).mp hlim
    by_contra hn
    linarith [mul_lt_mul_of_pos_right hc' (lt_of_le_of_ne hL (Ne.symm hn))]
  have htH : Tendsto H atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha; exact nnH.mono fun _ hn => ha.trans_le hn
    · intro b hb; exact eventually_lt_of_limsup_lt (hL0.trans_lt hb) hbound
  have hf0 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, p.recruitment (B t) (H t) ≤ 0 + ε := by
    have lim := (tendsto_order.mp htH).2 (ε * p.survival / c) (div_pos (mul_pos hε p.surv_pos) hc)
    filter_upwards [lim, eventually_ge_atTop (-p.τ)] with t ht hs
    have hh := (lt_div_iff₀ hc).mp ht
    have := cap t hs
    rw [zero_add]
    exact (mul_le_mul_iff_right₀ p.surv_pos).mp (by nlinarith only [this, hh])
  have htB : Tendsto B atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact (eventually_ge_atTop (-p.τ)).mono fun s hs => ha.trans_le (sign s hs).1
    · intro b hb
      have ev := eventually_le_of_hasDerivWithinAt_le
        (t₀ := 0) p.db_pos (h.brood_cont.mono (Ici_subset_Ici.2 (neg_nonpos.mpr hτ)))
        (fun s hs => (h.derivatives s hs).1) hf0 (fun s hs => by
          have hdel := sign (s - p.τ) (by linarith)
          have hΦ : 0 ≤ p.recruitment (B (s - p.τ)) (H (s - p.τ)) :=
            div_nonneg (mul_nonneg p.r_pos.le (sq_nonneg _)) (p.den_pos hdel.1 _).le
          exact sub_le_self _ (mul_nonneg p.surv_pos.le hΦ)) (half_pos hb)
      exact ev.mono fun _ hs => (by simpa only [zero_div, zero_add] using hs : _ ≤ b / 2).trans_lt
        (half_lt_self hb)
  exact htB.prodMk_nhds htH

-- On a compact biological box the rational recruitment map is smooth. Extend it first,
-- then clip the output (not the mortality terms), so the extended flux stays between 0 and r.
private theorem extend_flux (p : Parameters) (M : ℝ) :
    ∃ (F : ℝ × ℝ → ℝ) (L : NNReal), LipschitzWith L F ∧ (∀ x, F x ∈ Icc 0 p.r) ∧
      EqOn F (fun x => p.recruitment x.1 x.2) (Icc 0 M ×ˢ Icc 0 M) := by
  let box := Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M
  have hC : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => p.recruitment x.1 x.2) box := by
    unfold recruitment
    apply ContDiffOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => (p.den_pos hx.1.1 _).ne'
  obtain ⟨L, hL⟩ := hC.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc (𝕜 := ℝ) 0 M).prod (convex_Icc 0 M))
    (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨g, hg, hagree⟩ := hL.extend_real
  refine ⟨fun x => max 0 (min (g x) p.r), L, (hg.min_const p.r).const_max 0,
    fun x => ⟨le_max_left _ _, max_le p.r_pos.le (min_le_right _ _)⟩, ?_⟩
  intro x hx
  have hD := p.den_pos hx.1.1 x.2
  have h₀ : 0 ≤ p.recruitment x.1 x.2 := div_nonneg (mul_nonneg p.r_pos.le (sq_nonneg _)) hD.le
  have h₁ : p.recruitment x.1 x.2 ≤ p.r := (div_le_iff₀ hD).2 (by
    nlinarith [mul_nonneg p.r_pos.le (add_nonneg p.K_pos.le (mul_nonneg p.α_nonneg hx.1.1))])
  dsimp only
  rw [← hagree hx, min_eq_left h₁, max_eq_right h₀]

private theorem solve_extended (p : Parameters) (F : ℝ × ℝ → ℝ) {L : NNReal}
    (hF : LipschitzWith L F) {φ : ℝ → ℝ × ℝ} (hc : ContinuousOn φ (Icc (-p.τ) 0)) :
    ∃ y : ℝ → ℝ × ℝ, Continuous y ∧ EqOn y φ (Icc (-p.τ) 0) ∧ ∀ t ≥ 0,
      HasDerivWithinAt y (F (y t) - p.db * (y t).1 - p.survival * F (y (t - p.τ)),
        p.survival * F (y (t - p.τ)) - p.dh * (y t).2) (Ici t) t := by
  let E := ℝ × ℝ
  let G (x : E × (Unit → E)) : E :=
    (F x.1 - p.db * x.1.1 - p.survival * F (x.2 ()), p.survival * F (x.2 ()) - p.dh * x.1.2)
  let c (a : ℝ) := a • ContinuousLinearMap.id ℝ ℝ
  have hnow := hF.comp (LipschitzWith.prod_fst (α := E) (β := Unit → E))
  have hlag := ((c p.survival).lipschitzWith.comp hF).comp
    ((LipschitzWith.eval (α := fun _ : Unit => E) ()).comp (LipschitzWith.prod_snd (α := E)))
  have hb := (c p.db).lipschitzWith.comp
    ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_fst (β := Unit → E)))
  have hh := (c p.dh).lipschitzWith.comp
    ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_fst (β := Unit → E)))
  have lip : ∃ C, LipschitzWith C G := ⟨_, (((hnow.sub hb).sub hlag).prodMk (hlag.sub hh))⟩
  obtain ⟨C, hC⟩ := lip
  obtain ⟨y, hy, hsol⟩ := MathlibExt.Analysis.ODE.DiscreteDelay.exists_isDelaySolution
    (f := fun _ x past => G (x, past)) (τ := fun _ : Unit => p.τ) (K := C) p.τ_pos.le
    (fun _ => ⟨p.τ_pos.le, le_rfl⟩) (hC.continuous.comp continuous_snd) (fun _ => hC) hc
  exact ⟨y, hy, hsol.eqOn_history, hsol.hasDerivWithinAt⟩

/-- Every compatible initial history has a global solution agreeing with both prescribed
coordinates everywhere on `[-τ,0]`. The rates use the original recruitment at all times. A
bounded Lipschitz extension constructs the trajectory; the cohort balance and mortality bounds
keep it in a box on which that extension agrees with the original recruitment.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: `B₀,H₀` are continuous and nonnegative on `[-τ,0]` and `B₀(0)` is the integral of
`exp(db s) Φ(B₀(s),H₀(s))` over that interval.
Sources: derived for Chen et al., arXiv:2003.09796v1, model (1) and Theorem 3.1, by the method
of steps. -/
theorem exists_solution (p : Parameters) {B₀ H₀ : ℝ → ℝ} (h : p.CompatibleHistory B₀ H₀) :
    ∃ B H : ℝ → ℝ, p.IsSolution B H ∧ EqOn B B₀ (Icc (-p.τ) 0) ∧ EqOn H H₀ (Icc (-p.τ) 0) := by
  obtain ⟨mB, hmB⟩ := isCompact_Icc.bddAbove_image h.brood_cont
  obtain ⟨mH, hmH⟩ := isCompact_Icc.bddAbove_image h.adult_cont
  let M := max (max mB mH) (max (p.r / p.db) (p.survival * p.r / p.dh))
  have hBM : p.r / p.db ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hHM : p.survival * p.r / p.dh ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hist (s : ℝ) (hs : s ∈ Icc (-p.τ) 0) : (B₀ s, H₀ s) ∈ Icc 0 M ×ˢ Icc 0 M :=
    ⟨⟨(h.nonneg s hs).1, (hmB (mem_image_of_mem _ hs)).trans
        ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨(h.nonneg s hs).2, (hmH (mem_image_of_mem _ hs)).trans
        ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  obtain ⟨F, L, hL, hrange, hF⟩ := p.extend_flux M
  obtain ⟨y, hy, hyhist, hyd⟩ := p.solve_extended F hL (h.brood_cont.prodMk h.adult_cont)
  let B (s : ℝ) := (y s).1
  let H (s : ℝ) := (y s).2
  let f (s : ℝ) := F (y s)
  have dB (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt B
      (f s - p.db * B s - p.survival * f (s - p.τ)) (Ici s) s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y s)).comp_hasDerivWithinAt s (hyd s hs)
  have dH (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt H
      (p.survival * f (s - p.τ) - p.dh * H s) (Ici s) s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y s)).comp_hasDerivWithinAt s (hyd s hs)
  have range_hist {s : ℝ} (hs : s ∈ Icc (-p.τ) 0) : y s ∈ Icc 0 M ×ˢ Icc 0 M := by
    rw [hyhist hs]; exact hist s hs
  have hzero : (0 : ℝ) ∈ Icc (-p.τ) 0 := ⟨neg_nonpos.mpr p.τ_pos.le, le_rfl⟩
  have init : B 0 = ∫ s in (-p.τ)..0, Real.exp (p.db * s) * f s := by
    calc B 0 = B₀ 0 := congrArg Prod.fst (hyhist hzero)
      _ = _ := h.brood_zero.trans (intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le hzero.1] at hs
        dsimp only [f]; rw [hF (range_hist hs), hyhist hs]))
  -- A linear upper barrier for either compartment; only the input flux is clipped.
  have cap {u v : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hu : Continuous u)
      (hu₀ : u 0 ≤ M) (du : ∀ s ≥ 0, HasDerivWithinAt u (v s) (Ici s) s)
      (dv : ∀ s ≥ 0, v s ≤ k * M - k * u s) {t : ℝ} (ht : 0 ≤ t) : u t ≤ M := by
    have hh := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
      hk hu.continuousOn du dv ht
    simpa [mul_div_cancel_left₀ _ hk.ne', max_eq_right (sub_nonpos.mpr hu₀)] using hh
  have box {s : ℝ} (hs : -p.τ ≤ s) : y s ∈ Icc 0 M ×ˢ Icc 0 M := by
    rcases le_or_gt s 0 with hle | hpos
    · exact range_hist ⟨hs, hle⟩
    have bpos := p.brood_nonneg_of_flux hpos.le hy.fst.continuousOn
      (hL.continuous.comp hy).continuousOn (fun t _ => (hrange (y t)).1) init
      (fun t ht => dB t ht.1.le)
    have apos : 0 ≤ H s := by
      apply MathlibExt.Analysis.ODE.DiscreteDelay.nonneg_of_hasDerivWithinAt_eq_mul_add
        (c := fun _ => -p.dh) (A := fun t => p.survival * f (t - p.τ)) (t₀ := 0) (t₁ := s)
        continuous_const hy.snd.continuousOn _ (fun t _ => mul_nonneg p.surv_pos.le (hrange _).1)
        (range_hist hzero).2.1 _ ⟨hpos.le, le_rfl⟩
      intro t ht
      apply (dH t ht.1).congr_deriv; ring
    refine ⟨⟨bpos, cap p.db_pos hy.fst (range_hist hzero).1.2 dB (fun t _ => ?_) hpos.le⟩,
      ⟨apos, cap p.dh_pos hy.snd (range_hist hzero).2.2 dH (fun t _ => ?_) hpos.le⟩⟩
    · have h₁ : f t ≤ p.r := (hrange _).2
      have h₂ : 0 ≤ p.survival * f (t - p.τ) := mul_nonneg p.surv_pos.le (hrange _).1
      linarith [(div_le_iff₀ p.db_pos).mp hBM]
    · have h₁ : f (t - p.τ) ≤ p.r := (hrange _).2
      linarith [(div_le_iff₀ p.dh_pos).mp hHM, mul_le_mul_of_nonneg_left h₁ p.surv_pos.le]
  have faithful {t : ℝ} (ht : -p.τ ≤ t) : f t = p.recruitment (B t) (H t) := hF (box ht)
  refine ⟨B, H, ⟨hy.fst.continuousOn, hy.snd.continuousOn, fun s hs =>
    ⟨(range_hist hs).1.1, (range_hist hs).2.1⟩, init.trans ?_, ?_⟩,
    fun _ hs => congrArg Prod.fst (hyhist hs), fun _ hs => congrArg Prod.snd (hyhist hs)⟩
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hzero.1] at hs
    exact congrArg (Real.exp (p.db * s) * ·) (faithful hs.1)
  · intro t ht
    have hb := dB t ht
    have hh := dH t ht
    have h₁ := faithful (hzero.1.trans ht)
    have h₂ := faithful (t := t - p.τ) (by linarith)
    rw [h₁, h₂] at hb
    rw [h₂] at hh
    exact ⟨hb, hh⟩

/-- Under the strict global extinction bound, every compatible initial history admits a global
solution agreeing with it on `[-τ,0]` and tending to `(0,0)`. `global_extinction` also gives
this same limit for every other solution with that history.

Parameters: `r, K, db, dh, τ > 0` and `α ≥ 0`.
Hypothesis: both histories are continuous and nonnegative on `[-τ,0]`, with initial brood equal
to the integral of `exp(db s) Φ(B₀(s),H₀(s))` on that interval.
Hypothesis: `r exp(-db τ)/(2 √K) < dh`.
Sources: Chen et al., arXiv:2003.09796v1, model (1), Theorems 3.1–3.2. -/
theorem extinction_from_history (p : Parameters) {B₀ H₀ : ℝ → ℝ} (h : p.CompatibleHistory B₀ H₀)
    (hcrit : p.r * p.survival / (2 * Real.sqrt p.K) < p.dh) :
    ∃ B H : ℝ → ℝ, p.IsSolution B H ∧ EqOn B B₀ (Icc (-p.τ) 0) ∧ EqOn H H₀ (Icc (-p.τ) 0) ∧
      Tendsto (fun t => (B t, H t)) atTop (𝓝 (0, 0)) := by
  obtain ⟨B, H, hsol, hb, hh⟩ := p.exists_solution h
  exact ⟨B, H, hsol, hb, hh, p.global_extinction hsol hcrit⟩

end Parameters
end Domains.Biology.DelayedHoneyBee
