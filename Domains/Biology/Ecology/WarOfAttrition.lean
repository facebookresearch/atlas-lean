/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The war of attrition: no pure ESS, and the exponential persistence strategy

In Maynard Smith's war of attrition (1974, §3) over a resource of value `v > 0`, each contestant
chooses the cost `m ≥ 0` it is prepared to pay, linear in display time. If `m₁ > m₂` the first
contestant receives `v - m₂` and the second receives `-m₂`; equal choices split the resource,
giving `v / 2 - m` each.

## Main definitions

* `payoff v m m'`: the payoff to strategy `m` against `m'` for resource value `v`.
* `exponentialStrategy v`: Maynard Smith's exponential persistence law `expMeasure v⁻¹`.
* `payoffAgainst v m μ`: expected payoff of pure strategy `m` against mixed strategy `μ`.
* `payoffOf v μ m`: expected payoff of mixed strategy `μ` against pure strategy `m`.

## Main results

* `no_pure_ess`: no pure strategy `m ≥ 0` is an ESS (`∃ m' ≥ 0, m' ≠ m ∧ E(m, m) < E(m', m)`).
* `payoffAgainst_exponential`: every pure strategy `m ≥ 0` earns `0` against
  `exponentialStrategy v`.
* `stable_against_pure`: `exponentialStrategy v` strictly beats every pure mutant `m > 0`
  against itself (`E(m, m) < E(I, m)`).

## References

* J. Maynard Smith, *The theory of games and the evolution of animal conflicts*, J. Theor. Biol.
  **47** (1974), 209–221, §3. https://doi.org/10.1016/0022-5193(74)90110-6
* D. T. Bishop and C. Cannings, *A generalized war of attrition*, J. Theor. Biol. **70** (1978),
  85–124. https://doi.org/10.1016/0022-5193(78)90304-1
-/

@[expose] public section

namespace Domains.Biology.Ecology.WarOfAttrition

open MeasureTheory Set

/-- **War of attrition payoff.** The payoff to a contestant prepared to pay `m` against one prepared
to pay `m'`, for a resource of value `v`: `v - m'` if `m' < m`, `-m` if `m < m'`, and `v / 2 - m`
if `m = m'`. -/
noncomputable def payoff (v m m' : ℝ) : ℝ :=
  if m' < m then v - m' else if m < m' then -m else v / 2 - m

/-- **Exponential persistence strategy.** Maynard Smith's mixed persistence strategy `I`:
Mathlib's exponential distribution `ProbabilityTheory.expMeasure v⁻¹` with rate `v⁻¹` and mean
`v` for `v > 0`. -/
noncomputable def exponentialStrategy (v : ℝ) : Measure ℝ :=
  ProbabilityTheory.expMeasure v⁻¹

/-- **Payoff against a mixed strategy.** The expected payoff `∫ x, payoff v m x ∂μ` of the pure
strategy `m` against a mixed strategy `μ` for resource value `v`. -/
noncomputable def payoffAgainst (v m : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, payoff v m x ∂μ

/-- **Payoff of a mixed strategy.** The expected payoff `∫ x, payoff v x m ∂μ` of a mixed strategy
`μ` against the pure strategy `m` for resource value `v`. -/
noncomputable def payoffOf (v : ℝ) (μ : Measure ℝ) (m : ℝ) : ℝ := ∫ x, payoff v x m ∂μ

private lemma integral_expMeasure {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.expMeasure r) =
      ∫ x in Ioi (0 : ℝ), (r * Real.exp (-(r * x))) * f x := by
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 r) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gammaPDF 1 r x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) (fun x hx => by
    have hlt : x < 0 := not_le.mp hx
    rw [ProbabilityTheory.gammaPDF_of_neg hlt]
    simp)]
  rw [integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hpdf : ProbabilityTheory.gammaPDF 1 r x = ENNReal.ofReal (r * Real.exp (-(r * x))) :=
    ProbabilityTheory.exponentialPDF_of_nonneg (le_of_lt hx)
  rw [hpdf, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma integrableOn_exp_tail {r : ℝ} (hr : 0 < r) (m c : ℝ) :
    IntegrableOn (fun x : ℝ => (r * Real.exp (-(r * x))) * c) (Ioi m) := by
  have hfun : (fun x : ℝ => (r * Real.exp (-(r * x))) * c) =
      fun x => (c * r) * Real.exp ((-r) * x) := by
    funext x
    rw [neg_mul]
    ring
  rw [hfun]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) m).const_mul (c * r)

private lemma integral_exp_tail {r : ℝ} (hr : 0 < r) (m c : ℝ) :
    ∫ x in Ioi m, (r * Real.exp (-(r * x))) * c = c * Real.exp (-(r * m)) := by
  have hfun : (fun x : ℝ => (r * Real.exp (-(r * x))) * c) =
      fun x => (c * r) * Real.exp ((-r) * x) := by
    funext x
    rw [neg_mul]
    ring
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) m, neg_mul]
  field_simp [hr.ne']

private lemma integrableOn_Ioc_of_eqOn_Ioo {m : ℝ} {f g : ℝ → ℝ}
    (hg : Continuous g) (heq : ∀ x ∈ Ioo 0 m, f x = g x) :
    IntegrableOn f (Ioc 0 m) := by
  refine IntegrableOn.congr_set_ae (t := Ioo 0 m) ?_ Ioo_ae_eq_Ioc.symm
  exact (hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun x hx => (heq x hx).symm) measurableSet_Ioo

private lemma integral_Ioc_eq_intervalIntegral_of_eqOn_Ioo {m : ℝ} (hm : 0 ≤ m) {f g : ℝ → ℝ}
    (heq : ∀ x ∈ Ioo 0 m, f x = g x) :
    ∫ x in Ioc 0 m, f x = ∫ x in (0 : ℝ)..m, g x := by
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm]

/-- The derivative of `t ↦ exp (-(v⁻¹ * t))` at `x` is `exp (-(v⁻¹ * x)) * (-v⁻¹)`. -/
private lemma hasDerivAt_exp_neg_inv_mul (v x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(v⁻¹ * t))) (Real.exp (-(v⁻¹ * x)) * (-v⁻¹)) x := by
  have h : HasDerivAt (fun t : ℝ => -(-Real.exp (-(v⁻¹ * t))))
      (-(v⁻¹ * Real.exp (-(v⁻¹ * x)))) x :=
    (ProbabilityTheory.hasDerivAt_neg_exp_mul_exp (r := v⁻¹) (x := x)).neg
  simpa only [neg_neg, neg_mul, mul_neg, mul_comm] using h

private lemma hasDerivAt_against_anti {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * Real.exp (-(v⁻¹ * t)))
      ((v⁻¹ * Real.exp (-(v⁻¹ * x))) * (v - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
  convert h1.mul (hasDerivAt_exp_neg_inv_mul v x) using 1
  field_simp [hv.ne']
  ring

private lemma hasDerivAt_of_anti {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + v) * Real.exp (-(v⁻¹ * t)))
      ((v⁻¹ * Real.exp (-(v⁻¹ * x))) * (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + v) 1 x := (hasDerivAt_id' x).add_const v
  convert h1.mul (hasDerivAt_exp_neg_inv_mul v x) using 1
  field_simp [hv.ne']
  ring

/-- **Integral of a piecewise function against `expMeasure r`.** For `r > 0` and `m ≥ 0`, let `f`
agree on `(0, m)` with a continuous `g` and equal the constant `c` on `(m, ∞)`. If `F` has
derivative `r * exp (-(r * x)) * g x` at every `x`, then
`∫ f ∂(expMeasure r) = F m - F 0 + c * exp (-(r * m))`. -/
private lemma integral_expMeasure_piecewise {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 ≤ m)
    {f g F : ℝ → ℝ} (c : ℝ) (hg : Continuous g)
    (hF : ∀ x, HasDerivAt F ((r * Real.exp (-(r * x))) * g x) x)
    (hIoo : ∀ x ∈ Ioo 0 m, f x = g x) (hIoi : ∀ x ∈ Ioi m, f x = c) :
    ∫ x, f x ∂(ProbabilityTheory.expMeasure r) = F m - F 0 + c * Real.exp (-(r * m)) := by
  rw [integral_expMeasure hr]
  have hdens_cont : Continuous fun x => (r * Real.exp (-(r * x))) * g x := by fun_prop
  have heq_Ioo : ∀ x ∈ Ioo 0 m,
      (r * Real.exp (-(r * x))) * f x = (r * Real.exp (-(r * x))) * g x :=
    fun x hx => by rw [hIoo x hx]
  have heq_Ioi : ∀ x ∈ Ioi m,
      (r * Real.exp (-(r * x))) * f x = (r * Real.exp (-(r * x))) * c :=
    fun x hx => by rw [hIoi x hx]
  have hint_Ioc : IntegrableOn (fun x => (r * Real.exp (-(r * x))) * f x) (Ioc 0 m) :=
    integrableOn_Ioc_of_eqOn_Ioo hdens_cont heq_Ioo
  have hint_Ioi : IntegrableOn (fun x => (r * Real.exp (-(r * x))) * f x) (Ioi m) :=
    (integrableOn_exp_tail hr m c).congr_fun (fun x hx => (heq_Ioi x hx).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
    integral_Ioc_eq_intervalIntegral_of_eqOn_Ioo hm heq_Ioo,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hdens_cont.intervalIntegrable 0 m),
    setIntegral_congr_fun measurableSet_Ioi heq_Ioi, integral_exp_tail hr m c]

/-- **No pure ESS** (Maynard Smith 1974, §3): for every resource value `v > 0` and pure strategy
`m ≥ 0`, there is a pure mutant `m' ≥ 0` with `m' ≠ m` that earns strictly more against `m` than
`m` earns against itself (`payoff v m m < payoff v m' m`).

Source: Maynard Smith (1974), §3. -/
theorem no_pure_ess (v : ℝ) (hv : 0 < v) (m : ℝ) (hm : 0 ≤ m) :
    ∃ m' : ℝ, 0 ≤ m' ∧ m' ≠ m ∧ payoff v m m < payoff v m' m := by
  refine ⟨m + 1, by linarith, by linarith, ?_⟩
  have hlt : m < m + 1 := by linarith
  simp only [payoff, lt_irrefl, ↓reduceIte, hlt]
  linarith

/-- **The exponential strategy equalizes payoffs** (Maynard Smith 1974, §3): for every resource
value `v > 0`, every pure strategy `m ≥ 0` earns expected payoff `0` against the exponential
persistence strategy `exponentialStrategy v` (`payoffAgainst v m (exponentialStrategy v) = 0`).

Source: Maynard Smith (1974), §3. -/
theorem payoffAgainst_exponential (v : ℝ) (hv : 0 < v) :
    ∀ m : ℝ, 0 ≤ m → payoffAgainst v m (exponentialStrategy v) = 0 := by
  intro m hm
  have heq_Ioo : ∀ x ∈ Ioo 0 m, payoff v m x = v - x := by
    intro x hx
    simp only [payoff, hx.2, ↓reduceIte]
  have heq_Ioi : ∀ x ∈ Ioi m, payoff v m x = -m := by
    intro x hx
    have hnot : ¬ x < m := not_lt.mpr (le_of_lt hx)
    simp only [payoff, hnot, mem_Ioi.mp hx, ↓reduceIte]
  rw [payoffAgainst, exponentialStrategy,
    integral_expMeasure_piecewise (inv_pos.mpr hv) hm (g := fun x => v - x)
      (F := fun t => t * Real.exp (-(v⁻¹ * t))) (-m) (by fun_prop) (hasDerivAt_against_anti hv)
      heq_Ioo heq_Ioi]
  ring

/-- **Stability against pure mutants** (Maynard Smith 1974, §3): for every resource value `v > 0`
and every positive pure mutant `m > 0`, the exponential persistence strategy `exponentialStrategy v`
earns strictly more against `m` than `m` earns against itself
(`payoff v m m < payoffOf v (exponentialStrategy v) m`).

Source: Maynard Smith (1974), §3. -/
theorem stable_against_pure (v : ℝ) (hv : 0 < v) (m : ℝ) (hm : 0 < m) :
    payoff v m m < payoffOf v (exponentialStrategy v) m := by
  have hr : 0 < v⁻¹ := inv_pos.mpr hv
  have hpayoff_mm : payoff v m m = v / 2 - m := by
    simp [payoff]
  have hpayoff_of : payoffOf v (exponentialStrategy v) m =
      2 * v * Real.exp (-(v⁻¹ * m)) - v := by
    have heq_Ioo : ∀ x ∈ Ioo 0 m, payoff v x m = -x := by
      intro x hx
      have hnot : ¬ m < x := not_lt.mpr (le_of_lt hx.2)
      simp only [payoff, hnot, hx.2, ↓reduceIte]
    have heq_Ioi : ∀ x ∈ Ioi m, payoff v x m = v - m := by
      intro x hx
      simp only [payoff, mem_Ioi.mp hx, ↓reduceIte]
    rw [payoffOf, exponentialStrategy,
      integral_expMeasure_piecewise hr hm.le (g := fun x => -x)
        (F := fun t => (t + v) * Real.exp (-(v⁻¹ * t))) (v - m) (by fun_prop)
        (hasDerivAt_of_anti hv) heq_Ioo heq_Ioi]
    simp
    ring
  rw [hpayoff_mm, hpayoff_of]
  let u : ℝ := v⁻¹ * m
  have hvu : v * u = m := mul_inv_cancel_left₀ hv.ne' m
  have hexp : Real.log 2 - u + 1 ≤ 2 * Real.exp (-u) := by
    have h1 := Real.add_one_le_exp (Real.log 2 - u)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hineq : (3 / 2 : ℝ) < 2 * Real.exp (-u) + u := by linarith
  have hscaled : v * (3 / 2) < v * (2 * Real.exp (-u) + u) :=
    mul_lt_mul_of_pos_left hineq hv
  have hrhs : v * (2 * Real.exp (-u) + u) = 2 * v * Real.exp (-(v⁻¹ * m)) + m := by
    dsimp only [u]
    calc v * (2 * Real.exp (-(v⁻¹ * m)) + v⁻¹ * m)
        = 2 * v * Real.exp (-(v⁻¹ * m)) + v * (v⁻¹ * m) := by ring
      _ = 2 * v * Real.exp (-(v⁻¹ * m)) + m := by rw [hvu]
  linarith

end Domains.Biology.Ecology.WarOfAttrition
