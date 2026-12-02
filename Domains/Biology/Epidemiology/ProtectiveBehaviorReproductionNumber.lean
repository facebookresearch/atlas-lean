/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control reproduction number under protective behavior and alternative hosts

In the static mosquito-host model, protection changes both exposure and the distribution of bites.
Each mosquito takes blood meals at a fixed rate, regardless of host availability. The control
reproduction number is the spectral radius of the next-generation matrix. We use the paper's
explicit formulas without deriving them from the differential equations.

## Conventions

`p` is the fraction of humans using protection. The probability `q` that protection fails weights
bites on protected humans relative to bites on unprotected humans in the same population.
`l = L / H` is the effective size `L` of the non-competent alternative-host population divided
by the human population `H`. A bite on one of these alternative hosts is a dead end for
transmission. `ρ` is the mosquito-to-human population ratio. The rates `βHM` and `βMH` are the
biting rate times the per-bite transmission probabilities, in the mosquito-to-human and
human-to-mosquito directions. `γ` and `μ` are the human recovery and mosquito death rates.
We take these four rates and `ρ` to be positive, so `R0 > 0`.

The model has `p, q ∈ [0, 1]` and `l ≥ 0`. The formulas are real functions, but no claim is made
at `p = 1, q = 0, l = 0`, where there are no available hosts and the bite denominator vanishes
(Remark 3). With `l = 0`, the full-adoption equality thus requires `q > 0`. For partial adoption,
the ratio is strictly decreasing even on the closed interval, although its derivative at `q = 1`
is zero. The minimization follows the published Proposition 5: `p ∈ (0, 1]`. At `p = 0` the
control number is constant in `q` and equal to the basic number.

## Main definitions

* `biteWeight`: the relative human bite weight.
* `R0`, `Rc`: the basic and control reproduction numbers.
* `alternativeHostThreshold`: the threshold `F(p,q)` for the alternative-host ratio.

## Main results

* `control_reproduction_number`: the threshold, the comparison and monotonicity without
  alternative hosts, and the minimum and uniform sufficient condition with alternative hosts.

## References

* S. De Reggi, A. Pugliese, M. Sensi, C. Soresina,
  *A model for mosquito-borne epidemic outbreaks with information-dependent protective behaviour*,
  Journal of Mathematical Biology 93(5) (2026), 58, §2, (3), (12)–(15), Proposition 2,
  Corollaries 3–4 and Proposition 5. <https://doi.org/10.1007/s00285-026-02472-5>
  (preprint arXiv:2511.16802).
-/

@[expose] public section

open Set

namespace Domains.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber

/-- The human bite weight `1 - p * (1 - q)`, where `p` is the fraction of humans using
protection and `q` is the probability that protection fails, both in `[0, 1]`. -/
def biteWeight (p q : ℝ) : ℝ := 1 - p * (1 - q)

/-- The basic reproduction number without protection, from the source's next-generation formula
(13). The model has positive transmission, recovery and death rates, a positive mosquito-to-human
population ratio `ρ`, and a nonnegative effective non-competent alternative-host ratio `l`. -/
noncomputable def R0 (βHM βMH γ μ ρ l : ℝ) : ℝ :=
  1 / (1 + l) * Real.sqrt (βHM * βMH / (γ * μ) * ρ)

/-- The control reproduction number at adoption fraction `p` and protection failure probability
`q`, given by the source's next-generation formula (12). The model has `p, q ∈ [0, 1]` and a
nonnegative effective non-competent alternative-host ratio `l`, with positive rates and mosquito
ratio as in `R0`. This formula uses Lean's convention `x / 0 = 0`. It has no model meaning at
`p = 1, q = 0, l = 0`, where the denominator vanishes because no hosts are available. -/
noncomputable def Rc (βHM βMH γ μ ρ l p q : ℝ) : ℝ :=
  R0 βHM βMH γ μ ρ l * ((1 + l) / (biteWeight p q + l)) * Real.sqrt (1 - p * (1 - q ^ 2))

/-- The threshold `F(p,q)` for the effective non-competent alternative-host ratio, given by
Proposition 2, formula (15). The criterion `Rc < R0` iff `l > F(p,q)` assumes `0 < p < 1`,
`0 ≤ q < 1`, `l ≥ 0`, and positive transmission, recovery and death rates and mosquito-to-human
population ratio. In particular, the criterion does not apply at zero adoption. -/
noncomputable def alternativeHostThreshold (p q : ℝ) : ℝ :=
  (1 - p) * (1 - q) / (Real.sqrt (1 - p * (1 - q ^ 2)) + q)

private noncomputable def exposure (p q : ℝ) : ℝ := Real.sqrt (1 - p * (1 - q ^ 2))

private theorem exposure_nonneg (p q : ℝ) : 0 ≤ exposure p q := Real.sqrt_nonneg _

private theorem radicand_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (q : ℝ) :
    0 ≤ 1 - p * (1 - q ^ 2) := by
  nlinarith [mul_nonneg hp₀ (sq_nonneg q)]

private theorem exposure_sq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (q : ℝ) :
    exposure p q ^ 2 = 1 - p * (1 - q ^ 2) := Real.sq_sqrt (radicand_nonneg hp₀ hp₁ q)

private theorem exposure_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (q : ℝ) :
    0 < exposure p q := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_nonneg hp₀ (sq_nonneg q)]

private theorem biteWeight_nonneg {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) :
    0 ≤ biteWeight p q := by
  unfold biteWeight
  nlinarith [mul_nonneg hp₀ hq]

private theorem biteWeight_pos {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hq : 0 ≤ q) :
    0 < biteWeight p q := by
  unfold biteWeight
  nlinarith [mul_nonneg hp₀ hq]

variable {βHM βMH γ μ ρ : ℝ}

private theorem R0_pos (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ) (hμ : 0 < μ)
    (hρ : 0 < ρ) {l : ℝ} (hl : 0 ≤ l) : 0 < R0 βHM βMH γ μ ρ l := by
  unfold R0
  exact mul_pos (div_pos one_pos (by linarith)) (Real.sqrt_pos.mpr (by positivity))

private theorem rc_ratio {l p q : ℝ} (hR : R0 βHM βMH γ μ ρ l ≠ 0) :
    Rc βHM βMH γ μ ρ l p q / R0 βHM βMH γ μ ρ l =
      (1 + l) / (biteWeight p q + l) * exposure p q := by
  change (R0 βHM βMH γ μ ρ l * _ * exposure p q) / _ = _
  rw [mul_assoc, mul_div_cancel_left₀ _ hR]

private theorem rc_ratio_zero {p q : ℝ} (hR : R0 βHM βMH γ μ ρ 0 ≠ 0) :
    Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0 = exposure p q / biteWeight p q := by
  rw [rc_ratio hR, div_mul_eq_mul_div₀]
  simp

private theorem rc_lt_iff {p q l : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) (hl : 0 ≤ l)
    (hR : 0 < R0 βHM βMH γ μ ρ l) : Rc βHM βMH γ μ ρ l p q < R0 βHM βMH γ μ ρ l ↔
      alternativeHostThreshold p q < l := by
  have hc := add_pos_of_pos_of_nonneg (biteWeight_pos hp.1.le hp.2 hq.1) hl
  have hs := exposure_pos hp.1.le hp.2 q
  have hsq := exposure_sq hp.1.le hp.2.le q
  have hs₁ : exposure p q < 1 := by
    change √(1 - p * (1 - q ^ 2)) < 1
    rw [Real.sqrt_lt' one_pos, one_pow]
    have hq₁ : 0 < 1 + q := by linarith [hq.1]
    have hq₂ : 0 < 1 - q ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hq.2) hq₁]
    linarith [mul_pos hp.1 hq₂]
  have hd := add_pos_of_pos_of_nonneg hs hq.1
  have hthreshold :
      alternativeHostThreshold p q * (1 - exposure p q) = exposure p q - biteWeight p q := by
    change (1 - p) * (1 - q) / (exposure p q + q) * (1 - exposure p q) = _
    rw [div_mul_eq_mul_div₀, div_eq_iff hd.ne']
    unfold biteWeight
    linear_combination -hsq
  rw [← div_lt_one₀ hR, rc_ratio hR.ne', div_mul_eq_mul_div₀, div_lt_one₀ hc]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ (sub_pos.mpr hs₁), hthreshold]
  constructor <;> intro h <;> linarith

private theorem biteWeight_sq_gap {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    exposure p q ^ 2 - biteWeight p q ^ 2 = p * (1 - p) * (1 - q) ^ 2 := by
  rw [exposure_sq hp₀ hp₁]
  unfold biteWeight
  ring

private theorem rc_zero_hosts_le {p q : ℝ} (hp : p ∈ Ico 0 1) (hq : 0 ≤ q)
    (hR : 0 < R0 βHM βMH γ μ ρ 0) :
    R0 βHM βMH γ μ ρ 0 ≤ Rc βHM βMH γ μ ρ 0 p q := by
  have hc := biteWeight_pos hp.1 hp.2 hq
  have hsq := biteWeight_sq_gap (q := q) hp.1 hp.2.le
  have hgap := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2.le)) (sq_nonneg (1 - q))
  have hcs : biteWeight p q ≤ exposure p q :=
    le_of_sq_le_sq (by linarith) (exposure_nonneg p q)
  have h : 1 ≤ Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0 := by
    rw [rc_ratio_zero hR.ne', le_div_iff₀ hc, one_mul]
    exact hcs
  simpa only [le_div_iff₀ hR, one_mul] using h

private theorem rc_zero_hosts_strict {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1)
    (hR : 0 < R0 βHM βMH γ μ ρ 0) :
    R0 βHM βMH γ μ ρ 0 < Rc βHM βMH γ μ ρ 0 p q := by
  have hc := biteWeight_pos hp.1.le hp.2 hq.1
  have hsq := biteWeight_sq_gap (q := q) hp.1.le hp.2.le
  have hgap := mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_pos (sub_pos.mpr hq.2))
  have hcs : biteWeight p q < exposure p q := by
    rw [← abs_of_nonneg hc.le, ← abs_of_nonneg (exposure_nonneg p q), ← sq_lt_sq]
    linarith
  have h : 1 < Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0 := by
    rw [rc_ratio_zero hR.ne', lt_div_iff₀ hc, one_mul]
    exact hcs
  simpa only [lt_div_iff₀ hR, one_mul] using h

private theorem full_adoption_eq {q : ℝ} (hq : 0 < q) (hR : 0 < R0 βHM βMH γ μ ρ 0) :
    Rc βHM βMH γ μ ρ 0 1 q = R0 βHM βMH γ μ ρ 0 := by
  have hc : biteWeight 1 q = q := by unfold biteWeight; ring
  have hs : exposure 1 q = q := by
    unfold exposure
    rw [show 1 - 1 * (1 - q ^ 2) = q ^ 2 by ring, Real.sqrt_sq hq.le]
  have hr : Rc βHM βMH γ μ ρ 0 1 q / R0 βHM βMH γ μ ρ 0 = 1 := by
    rw [rc_ratio_zero hR.ne', hc, hs, div_self hq.ne']
  simpa only [div_eq_iff hR.ne', one_mul] using hr

private theorem hasDerivAt_exposure_ratio {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : 0 ≤ q) :
    HasDerivAt (fun x => exposure p x / biteWeight p x)
      ((2 * p * q / (2 * exposure p q) * biteWeight p q - exposure p q * p) /
        biteWeight p q ^ 2) q := by
  have ha : HasDerivAt (fun x : ℝ => 1 - p * (1 - x ^ 2)) (2 * p * q) q := by
    have h := ((((hasDerivAt_id q).pow 2).const_sub 1).const_mul p).const_sub 1
    convert h using 1
    · rfl
    · simp [id, pow_one]
      ring
  have hn := (Real.sqrt_ne_zero'.mp (exposure_pos hp.1.le hp.2 q).ne').ne'
  have hs : HasDerivAt (exposure p) (2 * p * q / (2 * exposure p q)) q := ha.sqrt hn
  have hc : HasDerivAt (biteWeight p) p q := by
    have h := (((hasDerivAt_id q).const_sub 1).const_mul p).const_sub 1
    convert h using 1
    · rfl
    · ring
  exact hs.div hc (biteWeight_pos hp.1.le hp.2 hq).ne'

private theorem deriv_ratio_neg {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) :
    deriv (fun q => exposure p q / biteWeight p q) q < 0 := by
  rw [(hasDerivAt_exposure_ratio hp hq.1).deriv]
  have hs := exposure_pos hp.1.le hp.2 q
  have hc := biteWeight_pos hp.1.le hp.2 hq.1
  have hnum : q * biteWeight p q - exposure p q ^ 2 = (1 - p) * (q - 1) := by
    rw [exposure_sq hp.1.le hp.2.le]
    unfold biteWeight
    ring
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hc)
  rw [sub_neg, div_mul_eq_mul_div₀, div_lt_iff₀ (mul_pos (by norm_num) hs)]
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hp.2) (sub_neg.mpr hq.2)
  have hpos : 0 < 2 * p := mul_pos (by norm_num) hp.1
  calc
    2 * p * q * biteWeight p q = (2 * p) * (q * biteWeight p q) := by ring
    _ < (2 * p) * exposure p q ^ 2 :=
      mul_lt_mul_of_pos_left (sub_neg.mp (hnum.trans_lt hneg)) hpos
    _ = exposure p q * p * (2 * exposure p q) := by ring

private theorem no_hosts_strictAnti {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hR : 0 < R0 βHM βMH γ μ ρ 0) :
    StrictAntiOn (fun q => Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0) (Icc 0 1) := by
  simp only [rc_ratio_zero hR.ne']
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · intro q hq
    exact (hasDerivAt_exposure_ratio hp hq.1).continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact deriv_ratio_neg hp ⟨hq.1.le, hq.2⟩

private theorem rc_factor (l p q : ℝ) :
    Rc βHM βMH γ μ ρ l p q = R0 βHM βMH γ μ ρ l * (1 + l) *
      (exposure p q / (biteWeight p q + l)) := by
  change _ * _ * exposure p q = _
  ring

private theorem rc_min {p l : ℝ} (hp : p ∈ Ioc 0 1) (hl : 0 < l)
    (hR : 0 < R0 βHM βMH γ μ ρ l) :
    let qMin := (1 - p) / (1 - p + l)
    qMin ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (Rc βHM βMH γ μ ρ l p) (Icc 0 1) qMin ∧
      Rc βHM βMH γ μ ρ l p qMin < R0 βHM βMH γ μ ρ l := by
  let a := 1 - p
  let b := a + l
  let qMin := a / b
  let d := b ^ 2 + p * a
  let f := fun q => exposure p q / (biteWeight p q + l)
  have ha : 0 ≤ a := sub_nonneg.mpr hp.2
  have hb : 0 < b := add_pos_of_nonneg_of_pos ha hl
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg hp.1.le ha)
  have hqMin : qMin ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hb.le, (div_le_one₀ hb).2 (le_add_of_nonneg_right hl.le)⟩
  have hden {q : ℝ} (hq : 0 ≤ q) : 0 < biteWeight p q + l :=
    add_pos_of_nonneg_of_pos (biteWeight_nonneg hp.1.le hp.2 hq) hl
  have hf {q : ℝ} (hq : 0 ≤ q) : 0 ≤ f q := div_nonneg (exposure_nonneg p q) (hden hq).le
  have hgap (q : ℝ) :
      exposure p q ^ 2 * d - a * (biteWeight p q + l) ^ 2 = p * (b * q - a) ^ 2 := by
    rw [exposure_sq hp.1.le hp.2]
    dsimp [d, b, a, biteWeight]
    ring
  have hbal : b * qMin = a := mul_div_cancel₀ a hb.ne'
  have hval : f qMin ^ 2 = a / d := by
    dsimp only [f]
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ (hden hqMin.1).ne') hd.ne']
    have h := hgap qMin
    rw [hbal, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact sub_eq_zero.mp h
  have hbase : 0 < 1 + l := by linarith
  have hscale : 0 < R0 βHM βMH γ μ ρ l * (1 + l) := mul_pos hR hbase
  refine ⟨hqMin, isMinOn_iff.mpr (fun q hq => ?_), ?_⟩
  · rw [rc_factor, rc_factor, mul_le_mul_iff_right₀ hscale]
    change f qMin ≤ f q
    apply le_of_sq_le_sq _ (hf hq.1)
    rw [hval]
    dsimp only [f]
    rw [div_pow, div_le_div_iff₀ hd (sq_pos_of_pos (hden hq.1))]
    exact sub_nonneg.mp ((hgap q).trans_ge (mul_nonneg hp.1.le (sq_nonneg _)))
  · have hlt : f qMin < 1 / (1 + l) := by
      rw [← abs_of_nonneg (hf hqMin.1), ← abs_of_nonneg (div_pos one_pos hbase).le,
        ← sq_lt_sq, hval, div_pow, div_lt_div_iff₀ hd (sq_pos_of_pos hbase), one_pow, one_mul]
      have hgap' : d - a * (1 + l) ^ 2 = p * l ^ 2 := by dsimp [d, b, a]; ring
      exact sub_pos.mp (hgap'.trans_gt (mul_pos hp.1 (sq_pos_of_pos hl)))
    calc
      Rc βHM βMH γ μ ρ l p qMin = R0 βHM βMH γ μ ρ l * (1 + l) * f qMin :=
        rc_factor l p qMin
      _ < R0 βHM βMH γ μ ρ l * (1 + l) * (1 / (1 + l)) := mul_lt_mul_of_pos_left hlt hscale
      _ = R0 βHM βMH γ μ ρ l := by field_simp

private theorem threshold_lt_uniform_bound {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) :
    alternativeHostThreshold p q < (1 - q) / (1 + q) := by
  have ha : 0 < 1 - p := sub_pos.mpr hp.2
  have hs := exposure_pos hp.1.le hp.2 q
  have hsmall : 1 - p < exposure p q := by
    have hprod := mul_pos hp.1 ha
    have hqprod := mul_nonneg hp.1.le (sq_nonneg q)
    rw [← abs_of_nonneg ha.le, ← abs_of_nonneg hs.le, ← sq_lt_sq, exposure_sq hp.1.le hp.2.le]
    nlinarith
  have hab : (1 - p) * (1 + q) < exposure p q + q := by
    nlinarith [mul_nonneg hp.1.le hq.1]
  change (1 - p) * (1 - q) / (exposure p q + q) < (1 - q) / (1 + q)
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hs hq.1) (by linarith [hq.1])]
  calc
    (1 - p) * (1 - q) * (1 + q) = (1 - q) * ((1 - p) * (1 + q)) := by ring
    _ < (1 - q) * (exposure p q + q) := mul_lt_mul_of_pos_left hab (sub_pos.mpr hq.2)

theorem Rc_lt_R0_iff (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ) (hμ : 0 < μ)
    (hρ : 0 < ρ) {p q l : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) (hl : 0 ≤ l) :
    Rc βHM βMH γ μ ρ l p q < R0 βHM βMH γ μ ρ l ↔ alternativeHostThreshold p q < l :=
  rc_lt_iff hp hq hl (R0_pos hβHM hβMH hγ hμ hρ hl)

theorem R0_le_Rc_no_alternative_hosts (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ)
    (hμ : 0 < μ) (hρ : 0 < ρ) {p q : ℝ} (hp : p ∈ Ico 0 1) (hq : q ∈ Ioc 0 1) :
    R0 βHM βMH γ μ ρ 0 ≤ Rc βHM βMH γ μ ρ 0 p q :=
  rc_zero_hosts_le hp hq.1.le (R0_pos hβHM hβMH hγ hμ hρ le_rfl)

theorem Rc_eq_R0_full_adoption_no_alternative_hosts (hβHM : 0 < βHM) (hβMH : 0 < βMH)
    (hγ : 0 < γ) (hμ : 0 < μ) (hρ : 0 < ρ) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    Rc βHM βMH γ μ ρ 0 1 q = R0 βHM βMH γ μ ρ 0 :=
  full_adoption_eq hq.1 (R0_pos hβHM hβMH hγ hμ hρ le_rfl)

theorem R0_lt_Rc_no_alternative_hosts (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ)
    (hμ : 0 < μ) (hρ : 0 < ρ) {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) :
    R0 βHM βMH γ μ ρ 0 < Rc βHM βMH γ μ ρ 0 p q :=
  rc_zero_hosts_strict hp hq (R0_pos hβHM hβMH hγ hμ hρ le_rfl)

theorem deriv_Rc_div_R0_neg_no_alternative_hosts (hβHM : 0 < βHM) (hβMH : 0 < βMH)
    (hγ : 0 < γ) (hμ : 0 < μ) (hρ : 0 < ρ) {p q : ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1) :
    deriv (fun x => Rc βHM βMH γ μ ρ 0 p x / R0 βHM βMH γ μ ρ 0) q < 0 := by
  simp only [rc_ratio_zero (R0_pos hβHM hβMH hγ hμ hρ le_rfl).ne']
  exact deriv_ratio_neg hp hq

theorem strictAntiOn_Rc_div_R0_no_alternative_hosts (hβHM : 0 < βHM) (hβMH : 0 < βMH)
    (hγ : 0 < γ) (hμ : 0 < μ) (hρ : 0 < ρ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    StrictAntiOn (fun q => Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0) (Icc 0 1) :=
  no_hosts_strictAnti hp (R0_pos hβHM hβMH hγ hμ hρ le_rfl)

theorem Rc_minimum (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ) (hμ : 0 < μ)
    (hρ : 0 < ρ) {p l : ℝ} (hp : p ∈ Ioc 0 1) (hl : 0 < l) :
    let qMin := (1 - p) / (1 - p + l)
    qMin ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (Rc βHM βMH γ μ ρ l p) (Icc 0 1) qMin ∧
      Rc βHM βMH γ μ ρ l p qMin < R0 βHM βMH γ μ ρ l :=
  rc_min hp hl (R0_pos hβHM hβMH hγ hμ hρ hl.le)

theorem Rc_lt_R0_of_uniform_bound (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ)
    (hμ : 0 < μ) (hρ : 0 < ρ) {p q l : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ico 0 1)
    (hl : (1 - q) / (1 + q) ≤ l) : Rc βHM βMH γ μ ρ l p q < R0 βHM βMH γ μ ρ l := by
  have hden : 0 ≤ 1 + q := by linarith [hq.1]
  have hl₀ := (div_nonneg (sub_nonneg.mpr hq.2.le) hden).trans hl
  exact (Rc_lt_R0_iff hβHM hβMH hγ hμ hρ hp hq hl₀).2
    ((threshold_lt_uniform_bound hp hq).trans_le hl)

/-- **Protective behavior and alternative hosts.** For positive rates and mosquito ratio:

1. If `0 < p < 1`, `0 ≤ q < 1` and `l ≥ 0`, then `Rc < R0` iff
   `alternativeHostThreshold p q < l`.
2. If `l = 0`, then `R0 ≤ Rc` for `0 ≤ p < 1` and `0 < q ≤ 1`, and `Rc = R0` at
   `p = 1` and `0 < q ≤ 1`. For `0 < p < 1` the comparison is strict and the ratio's derivative
   is negative on `0 ≤ q < 1`; the ratio is strictly decreasing on `[0, 1]`.
3. If `l > 0` and `0 < p ≤ 1`, the minimum over `q ∈ [0, 1]` is attained at
   `(1 - p) / (1 - p + l)` and is strictly below `R0`. For `0 ≤ q < 1`, the bound
   `(1 - q) / (1 + q) ≤ l` guarantees `Rc < R0` at every `0 < p < 1`. -/
theorem control_reproduction_number (hβHM : 0 < βHM) (hβMH : 0 < βMH) (hγ : 0 < γ)
    (hμ : 0 < μ) (hρ : 0 < ρ) :
    (∀ {p q l : ℝ}, p ∈ Ioo 0 1 → q ∈ Ico 0 1 → 0 ≤ l →
      (Rc βHM βMH γ μ ρ l p q < R0 βHM βMH γ μ ρ l ↔
        alternativeHostThreshold p q < l)) ∧
    ((∀ {p q : ℝ}, p ∈ Ico 0 1 → q ∈ Ioc 0 1 →
        R0 βHM βMH γ μ ρ 0 ≤ Rc βHM βMH γ μ ρ 0 p q) ∧
      (∀ {q : ℝ}, q ∈ Ioc 0 1 → Rc βHM βMH γ μ ρ 0 1 q = R0 βHM βMH γ μ ρ 0) ∧
      (∀ {p q : ℝ}, p ∈ Ioo 0 1 → q ∈ Ico 0 1 →
        R0 βHM βMH γ μ ρ 0 < Rc βHM βMH γ μ ρ 0 p q ∧
          deriv (fun x => Rc βHM βMH γ μ ρ 0 p x / R0 βHM βMH γ μ ρ 0) q < 0) ∧
      (∀ {p : ℝ}, p ∈ Ioo 0 1 →
        StrictAntiOn (fun q => Rc βHM βMH γ μ ρ 0 p q / R0 βHM βMH γ μ ρ 0)
          (Icc 0 1))) ∧
    ((∀ {p l : ℝ}, p ∈ Ioc 0 1 → 0 < l →
      let qMin := (1 - p) / (1 - p + l)
      qMin ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (Rc βHM βMH γ μ ρ l p) (Icc 0 1) qMin ∧
        Rc βHM βMH γ μ ρ l p qMin < R0 βHM βMH γ μ ρ l) ∧
      (∀ {p q l : ℝ}, p ∈ Ioo 0 1 → q ∈ Ico 0 1 → (1 - q) / (1 + q) ≤ l →
        Rc βHM βMH γ μ ρ l p q < R0 βHM βMH γ μ ρ l)) := by
  exact ⟨fun hp hq hl => Rc_lt_R0_iff hβHM hβMH hγ hμ hρ hp hq hl,
    ⟨fun hp hq => R0_le_Rc_no_alternative_hosts hβHM hβMH hγ hμ hρ hp hq,
      fun hq => Rc_eq_R0_full_adoption_no_alternative_hosts hβHM hβMH hγ hμ hρ hq,
      fun hp hq => ⟨R0_lt_Rc_no_alternative_hosts hβHM hβMH hγ hμ hρ hp hq,
        deriv_Rc_div_R0_neg_no_alternative_hosts hβHM hβMH hγ hμ hρ hp hq⟩,
      fun hp => strictAntiOn_Rc_div_R0_no_alternative_hosts hβHM hβMH hγ hμ hρ hp⟩,
    ⟨fun hp hl => Rc_minimum hβHM hβMH hγ hμ hρ hp hl,
      fun hp hq hl => Rc_lt_R0_of_uniform_bound hβHM hβMH hγ hμ hρ hp hq hl⟩⟩

end Domains.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber
