/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.Logistic

import PhyslibExt.Chemistry.PlugFlow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Autocatalysis in plug flow and in a stirred tank

For the isothermal, constant-density reaction `A + B → 2B`, the total concentration
`T = cAf + cBf` is conserved, so the rate of consumption of `A` is `k * cA * (T - cA)`.
With positive feeds, the plug-flow profile solves this balance in residence time and is unique
on the nonnegative half-line among trajectories starting at `cAf`. With positive rate, feeds,
and residence time, the stirred-tank balance has exactly one outlet in `[0, cAf]`, strictly
inside this physical interval.
For `k = τ = 1` and feeds `99/100` and `1/100`, plug-flow conversion is less than `17/1000`,
whereas stirred-tank conversion is `1/11`. This is a comparison at those parameters only.

## Reference

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., §4.3, Eq. 4.40 (steady stirred-tank balance), and §4.7 (reactor comparisons).
  <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>. The benchmark is calculated here.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AutocatalyticReactorComparison

open Set

/-- The logistic plug-flow concentration of `A` at residence time `τ`. The expression is
defined for all real inputs; positive feeds make its denominator positive for every real `k, τ`.
The physical parameters have positive rate and feeds and nonnegative residence time. -/
noncomputable def pfrOutletA (k cAf cBf τ : ℝ) : ℝ :=
  (cAf + cBf) * cAf / (cAf + cBf * Real.exp (k * (cAf + cBf) * τ))

open MathlibExt.Biology.Dynamics.Logistic

/-- For all real rates, feeds, and times, the plug-flow formula equals the logistic formula
with growth rate `-k * (cAf + cBf)`, capacity `cAf + cBf`, and initial parameter `cAf`.
This algebraic identity uses total real division even when the common denominator vanishes. -/
theorem pfrOutletA_eq_logistic (k cAf cBf τ : ℝ) :
    pfrOutletA k cAf cBf τ = logistic (-(k * (cAf + cBf))) (cAf + cBf) cAf τ := by
  unfold pfrOutletA logistic
  rw [neg_mul, Real.exp_neg]
  let E := Real.exp (k * (cAf + cBf) * τ)
  have he : E ≠ 0 := (Real.exp_pos _).ne'
  have hd : cAf + cBf + cAf * (E⁻¹ - 1) = (cAf + cBf * E) * E⁻¹ := by
    field_simp [he]
    ring
  rw [hd, mul_div_mul_right _ _ (inv_ne_zero he)]

/-- For positive feeds and any real rate, the plug-flow concentration at time zero is the feed. -/
theorem pfrOutletA_zero {cAf cBf : ℝ} (ha : 0 < cAf) (hb : 0 < cBf) (k : ℝ) :
    pfrOutletA k cAf cBf 0 = cAf := by
  rw [pfrOutletA_eq_logistic, logistic_zero _ (add_pos ha hb).ne']

/-- With positive feeds, the plug-flow concentration lies strictly between zero and the
conserved total concentration for every real rate and time (in particular for physical times). -/
theorem pfrOutletA_mem_Ioo {cAf cBf : ℝ} (ha : 0 < cAf) (hb : 0 < cBf) (k τ : ℝ) :
    pfrOutletA k cAf cBf τ ∈ Ioo 0 (cAf + cBf) := by
  have he := mul_pos hb (Real.exp_pos (k * (cAf + cBf) * τ))
  exact ⟨div_pos (mul_pos (add_pos ha hb) ha) (add_pos ha he),
    (div_lt_iff₀ (add_pos ha he)).mpr
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) (add_pos ha hb))⟩

/-- With positive feeds, the plug-flow profile has derivative `-k * cA * (cAf + cBf - cA)`
at every real time for any real `k`. Here `cAf + cBf - cA` is the concentration of B. -/
theorem hasDerivAt_pfrOutletA {cAf cBf : ℝ} (ha : 0 < cAf) (hb : 0 < cBf) (k τ : ℝ) :
    HasDerivAt (pfrOutletA k cAf cBf)
      (-k * pfrOutletA k cAf cBf τ * (cAf + cBf - pfrOutletA k cAf cBf τ)) τ := by
  let T := cAf + cBf
  have hT : 0 < T := add_pos ha hb
  have hd := logistic_denom_pos (r := -(k * T)) (t := τ) hT ha
    (Or.inr (le_add_of_nonneg_right hb.le))
  have heq : pfrOutletA k cAf cBf = logistic (-(k * T)) T cAf :=
    funext (pfrOutletA_eq_logistic k cAf cBf)
  rw [heq]
  apply (hasDerivAt_logistic hT.ne' hd.ne').congr_deriv
  change -(k * T) * _ * (1 - _ / T) = -k * _ * (T - _)
  field_simp [hT.ne']

-- On a finite time interval, the two continuous trajectories visit a compact set. A smooth
-- polynomial rate is Lipschitz there; no bounds on the competing trajectory need be assumed.
private theorem eqOn_of_rate {F f g : ℝ → ℝ} {b : ℝ} (hF : ContDiff ℝ 1 F)
    (hf : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (F (f t)) (Icc 0 b) t)
    (hg : ∀ t ∈ Icc 0 b, HasDerivWithinAt g (F (g t)) (Icc 0 b) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 b) := by
  have hfc : ContinuousOn f (Icc 0 b) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 b) := fun t ht ↦ (hg t ht).continuousWithinAt
  let s := f '' Icc 0 b ∪ g '' Icc 0 b
  have hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ s)
    (fun _ _ ↦ hK) hfc (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht ↦ Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    hgc (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht ↦ Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    h0

private theorem pfr_eqOn_interval {k cAf cBf b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < cAf) (hb : 0 < cBf) (h0 : f 0 = cAf)
    (hf : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (-k * f t * (cAf + cBf - f t)) (Icc 0 b) t) :
    EqOn f (pfrOutletA k cAf cBf) (Icc 0 b) :=
  eqOn_of_rate ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)) hf
    (fun t _ ↦ (hasDerivAt_pfrOutletA ha hb k t).hasDerivWithinAt)
    (h0.trans (pfrOutletA_zero ha hb k).symm)

/-- For positive feeds and any real `k`, a trajectory with initial value `cAf` satisfying the
logistic balance within `[0, ∞)` at every nonnegative time agrees there with the plug-flow
profile. No bounds on the trajectory or derivatives at negative times are assumed. -/
theorem pfrOutletA_unique {k cAf cBf : ℝ} {f : ℝ → ℝ} (ha : 0 < cAf) (hb : 0 < cBf)
    (h0 : f 0 = cAf)
    (hf : ∀ t ∈ Ici 0, HasDerivWithinAt f (-k * f t * (cAf + cBf - f t)) (Ici 0) t) :
    EqOn f (pfrOutletA k cAf cBf) (Ici 0) := by
  intro t ht
  exact pfr_eqOn_interval ha hb h0 (fun u hu ↦ (hf u hu.1).mono Icc_subset_Ici_self)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

/-- For constant flow `Q > 0`, volume `V ≥ 0`, positive feeds, and any real `k`, a
volume-coordinate profile starting at `cAf` and satisfying the autocatalytic plug-flow balance
within `[0,V]` has outlet `pfrOutletA k cAf cBf (V/Q)`. This includes the zero-volume case. -/
theorem outlet_eq_of_volume_balance {k cAf cBf Q V : ℝ} {c : ℝ → ℝ} (hQ : 0 < Q) (hV : 0 ≤ V)
    (ha : 0 < cAf) (hb : 0 < cBf) (h0 : c 0 = cAf)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt c (Q⁻¹ • (-k * c v * (cAf + cBf - c v)))
      (Icc 0 V) v) : c V = pfrOutletA k cAf cBf (V / Q) := by
  obtain ⟨hbatch, ⟨ht, hout⟩, _, _⟩ := _root_.Chemistry.PlugFlow.batch_in_residence_time
    hQ hV (fun a : ℝ ↦ -k * a * (cAf + cBf - a)) cAf
  obtain ⟨hb0, hbd⟩ := (hbatch c).mp ⟨h0, hc⟩
  exact (hout c).symm.trans (pfr_eqOn_interval ha hb hb0 hbd ht)

/-- Fraction of feed A consumed in plug flow, `1 - cA/cAf`. The formula is total over the
reals; the physical conversion uses positive `k, cAf, cBf` and nonnegative residence time. -/
noncomputable def pfrConversion (k cAf cBf τ : ℝ) : ℝ := 1 - pfrOutletA k cAf cBf τ / cAf

/-- Smaller quadratic root of the stirred-tank balance when `k, cAf, cBf, τ` are positive.
The expression is defined for all real inputs using real square root and division; it specifies
no physical steady state outside the positive-parameter regime. -/
noncomputable def cstrOutletA (k cAf cBf τ : ℝ) : ℝ :=
  let q := τ * k
  let u := 1 + q * (cAf + cBf)
  (u - Real.sqrt (u ^ 2 - 4 * q * cAf)) / (2 * q)

/-- Fraction of feed A consumed in the stirred tank, `1 - cA/cAf`. It is defined on all real
inputs and uses the physical steady-state root for positive `k, cAf, cBf, τ`. -/
noncomputable def cstrConversion (k cAf cBf τ : ℝ) : ℝ := 1 - cstrOutletA k cAf cBf τ / cAf

-- The feed lies strictly between the roots: the discriminant exceeds `(u - 2*q*a)^2`.
private theorem root_separation {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    let u := 1 + q * (a + b)
    let D := u ^ 2 - 4 * q * a
    let lo := (u - Real.sqrt D) / (2 * q)
    let hi := (u + Real.sqrt D) / (2 * q)
    0 ≤ D ∧ lo ∈ Ioo 0 a ∧ a < hi := by
  intro u D lo hi
  have hden : 0 < 2 * q := by positivity
  have hgap : (u - 2 * q * a) ^ 2 < D := by
    dsimp [D, u]
    nlinarith [mul_pos (mul_pos (sq_pos_of_pos hq) ha) hb]
  have hD := (sq_nonneg _).trans hgap.le
  have hu : 0 < u := by dsimp [u]; positivity
  have hs : Real.sqrt D < u := (Real.sqrt_lt' hu).mpr (by dsimp [D]; nlinarith [mul_pos hq ha])
  have hl := Real.lt_sqrt_of_sq_lt hgap
  have hr := Real.lt_sqrt_of_sq_lt (show (-(u - 2 * q * a)) ^ 2 < D by rwa [neg_sq])
  exact ⟨hD, ⟨div_pos (sub_pos.mpr hs) hden, (div_lt_iff₀ hden).mpr (by linarith)⟩,
    (lt_div_iff₀ hden).mpr (by linarith)⟩

/-- For positive rate, feeds, and residence time, the smaller quadratic root lies strictly
between zero and the feed concentration of A. -/
theorem cstrOutletA_mem_Ioo {k cAf cBf τ : ℝ} (hk : 0 < k) (ha : 0 < cAf) (hb : 0 < cBf)
    (hτ : 0 < τ) : cstrOutletA k cAf cBf τ ∈ Ioo 0 cAf :=
  (root_separation (mul_pos hτ hk) ha hb).2.1

/-- For positive rate, feeds, and residence time, a candidate in the closed physical interval
`[0, cAf]` satisfies the steady stirred-tank balance if and only if it is the smaller quadratic
root `cstrOutletA`. In particular neither endpoint is a second steady state. -/
theorem cstr_balance_iff {k cAf cBf τ x : ℝ} (hk : 0 < k) (ha : 0 < cAf) (hb : 0 < cBf)
    (hτ : 0 < τ) (hx : x ∈ Icc 0 cAf) :
    cAf - x = τ * k * x * (cAf + cBf - x) ↔ x = cstrOutletA k cAf cBf τ := by
  let q := τ * k
  let u := 1 + q * (cAf + cBf)
  let D := u ^ 2 - 4 * q * cAf
  have hq : 0 < q := mul_pos hτ hk
  obtain ⟨hD, _, hhi⟩ := root_separation hq ha hb
  have hdisc : discrim q (-u) cAf = Real.sqrt D * Real.sqrt D := by
    rw [← sq, Real.sq_sqrt hD]
    dsimp [discrim, D]
    ring
  have hroots := quadratic_eq_zero_iff hq.ne' hdisc x
  rw [neg_neg] at hroots
  have hquad : cAf - x = q * x * (cAf + cBf - x) ↔ q * (x * x) + -u * x + cAf = 0 := by
    dsimp [u]
    constructor <;> intro h <;> linarith only [h]
  change cAf - x = q * x * (cAf + cBf - x) ↔ x = (u - Real.sqrt D) / (2 * q)
  rw [hquad, hroots, or_iff_right ((hx.2.trans_lt hhi).ne)]

/-- At rate and residence time one, with A and B feeds `99/100` and `1/100`, the plug-flow
outlet concentration of A is exactly `99/(99 + exp 1)`. -/
theorem benchmark_pfrOutletA : pfrOutletA 1 (99/100) (1/100) 1 = 99 / (99 + Real.exp 1) := by
  norm_num [pfrOutletA]
  field_simp

/-- At rate and residence time one with feeds `(99/100, 1/100)`, plug-flow conversion is
`(exp 1 - 1)/(exp 1 + 99)`. -/
theorem benchmark_pfrConversion :
    pfrConversion 1 (99/100) (1/100) 1 = (Real.exp 1 - 1) / (Real.exp 1 + 99) := by
  rw [pfrConversion, benchmark_pfrOutletA, add_comm 99]
  field_simp
  ring

/-- At rate and residence time one with feeds `(99/100, 1/100)`, plug-flow conversion is
strictly below `17/1000`. -/
theorem benchmark_pfrConversion_lt : pfrConversion 1 (99/100) (1/100) 1 < 17 / 1000 := by
  rw [benchmark_pfrConversion, div_lt_iff₀ (by positivity : 0 < Real.exp 1 + 99)]
  linarith only [Real.exp_one_lt_d9]

/-- At rate and residence time one with feeds `(99/100, 1/100)`, the unique physical
stirred-tank outlet is `9/10`. It satisfies `x² - 2x + 99/100 = 0`. -/
theorem benchmark_cstrOutletA : cstrOutletA 1 (99/100) (1/100) 1 = 9 / 10 := by
  symm
  apply (cstr_balance_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).mp
  norm_num

/-- At rate and residence time one with feeds `(99/100, 1/100)`, stirred-tank conversion
is exactly `1/11` and hence exceeds `9/100`. -/
theorem benchmark_cstrConversion : cstrConversion 1 (99/100) (1/100) 1 = 1 / 11 ∧
    9 / 100 < cstrConversion 1 (99/100) (1/100) 1 := by
  rw [cstrConversion, benchmark_cstrOutletA]
  norm_num

/-- At `k = τ = 1` and feeds `(99/100, 1/100)`, the closed-form plug-flow conversion is
strictly less than the closed-form stirred-tank conversion. -/
theorem benchmark_conversion_lt :
    pfrConversion 1 (99/100) (1/100) 1 < cstrConversion 1 (99/100) (1/100) 1 :=
  benchmark_pfrConversion_lt.trans ((by norm_num : (17/1000 : ℝ) < 9/100).trans
    benchmark_cstrConversion.2)

/-- For `A + B → 2B` at `k = 1` with feed `(99/100, 1/100)`, suppose a plug-flow reactor has
constant flow `Q > 0`, volume `V` with residence time `V/Q = 1`, and a profile `c` starting
at the A feed and satisfying the volume balance within `[0, V]`. Its outlet conversion
`1 - c V / (99/100)` is strictly less than the stirred tank's at the same residence time. -/
theorem stirredTank_outperforms_plugFlow {Q V : ℝ} {c : ℝ → ℝ} (hQ : 0 < Q) (hτ : V / Q = 1)
    (h0 : c 0 = 99 / 100)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt c (Q⁻¹ • (-c v * (1 - c v))) (Icc 0 V) v) :
    1 - c V / (99 / 100) < cstrConversion 1 (99 / 100) (1 / 100) 1 := by
  have hV : 0 ≤ V := by simpa [(div_eq_iff hQ.ne').mp hτ] using hQ.le
  have hout := outlet_eq_of_volume_balance (k := 1) (cBf := 1 / 100) hQ hV
    (by norm_num) (by norm_num) h0 (fun v hv ↦ by
      simpa only [neg_one_mul, show (99 / 100 + 1 / 100 : ℝ) = 1 by norm_num] using hc v hv)
  rw [hout, hτ]
  exact benchmark_conversion_lt

end Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
