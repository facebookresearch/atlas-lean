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

## References

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., §4.3, Eq. 4.40 (steady stirred-tank balance), and §4.7 (reactor comparisons).
  <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>.
- O. Levenspiel, *Chemical Reaction Engineering*, for the comparison of reactor types with
  autocatalytic kinetics, as cited by Rawlings and Ekerdt in §4.7, p. 159. The numerical
  benchmark above is calculated here.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AutocatalyticReactorComparison

open Set

/-- The plug-flow outlet concentration of `A` at residence time `τ` is
`(cAf + cBf) * cAf / (cAf + cBf * Real.exp (k * (cAf + cBf) * τ))`.
If the denominator vanishes, the value is `0` by the convention `x / 0 = 0`. -/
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

/-- For positive feeds and any real `k`, a trajectory `f` with `f 0 = cAf` satisfying
`f'(τ) = -k * f(τ) * (cAf + cBf - f(τ))` within `[0, ∞)` agrees there with `pfrOutletA`.
No bounds on `f` or derivatives at negative times are assumed. -/
theorem pfrOutletA_unique {k cAf cBf : ℝ} {f : ℝ → ℝ} (ha : 0 < cAf) (hb : 0 < cBf)
    (h0 : f 0 = cAf)
    (hf : ∀ t ∈ Ici 0, HasDerivWithinAt f (-k * f t * (cAf + cBf - f t)) (Ici 0) t) :
    EqOn f (pfrOutletA k cAf cBf) (Ici 0) := by
  intro t ht
  exact pfr_eqOn_interval ha hb h0 (fun u hu ↦ (hf u hu.1).mono Icc_subset_Ici_self)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

/-- For constant flow `Q > 0`, volume `V ≥ 0`, positive feeds and any real `k`, a profile `c`
with `c 0 = cAf` satisfying `Q * c'(v) = -k * c(v) * (cAf + cBf - c(v))` within `[0, V]`
has outlet `c V = pfrOutletA k cAf cBf (V / Q)`. This includes the zero-volume case. -/
theorem outlet_eq_of_volume_balance {k cAf cBf Q V : ℝ} {c : ℝ → ℝ} (hQ : 0 < Q) (hV : 0 ≤ V)
    (ha : 0 < cAf) (hb : 0 < cBf) (h0 : c 0 = cAf)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt c (Q⁻¹ • (-k * c v * (cAf + cBf - c v)))
      (Icc 0 V) v) : c V = pfrOutletA k cAf cBf (V / Q) := by
  obtain ⟨hbatch, ⟨ht, hout⟩, _, _⟩ := _root_.Chemistry.PlugFlow.batch_in_residence_time
    hQ hV (fun a : ℝ ↦ -k * a * (cAf + cBf - a)) cAf
  obtain ⟨hb0, hbd⟩ := (hbatch c).mp ⟨h0, hc⟩
  exact (hout c).symm.trans (pfr_eqOn_interval ha hb hb0 hbd ht)

/-- The fraction of feed A consumed in plug flow is `1 - pfrOutletA k cAf cBf τ / cAf`.
It is `1` when `cAf = 0`, since `x / 0 = 0`. -/
noncomputable def pfrConversion (k cAf cBf τ : ℝ) : ℝ := 1 - pfrOutletA k cAf cBf τ / cAf

/-- The stirred-tank outlet concentration of `A` is `(u - √(u² - 4 * q * cAf)) / (2 * q)`,
where `q = τ * k` and `u = 1 + q * (cAf + cBf)`. The value is `0` when `τ * k = 0`, and
the real square root uses the convention `√y = 0` for `y ≤ 0`. -/
noncomputable def cstrOutletA (k cAf cBf τ : ℝ) : ℝ :=
  let q := τ * k
  let u := 1 + q * (cAf + cBf)
  (u - Real.sqrt (u ^ 2 - 4 * q * cAf)) / (2 * q)

/-- The fraction of feed A consumed in the stirred tank is `1 - cstrOutletA k cAf cBf τ / cAf`.
It is `1` when `cAf = 0`, since `x / 0 = 0`. -/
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

/-- For positive rate, feeds and residence time, a candidate `x` in `[0, cAf]` satisfies
`cAf - x = τ * k * x * (cAf + cBf - x)` if and only if `x = cstrOutletA k cAf cBf τ`. -/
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

/-- At the benchmark, `cstrOutletA 1 (99/100) (1/100) 1 = 9/10`. -/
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

/-- For `A + B → 2B` with `k = 1`, feeds `(99/100, 1/100)`, `Q > 0` and `V/Q = 1`, any
profile starting at the A feed and satisfying `Q * cA'(v) = -cA(v) * (1 - cA(v))` within
`[0, V]` has outlet `99 / (99 + exp 1)` and conversion `(exp 1 - 1) / (exp 1 + 99)`, below
`17/1000`. The unique stirred-tank outlet in `[0, 99/100]` is `9/10`; its conversion is
`1/11`, above `9/100` and strictly greater than the plug-flow conversion. -/
theorem stirredTank_outperforms_plugFlow_benchmark {Q V : ℝ} {cA : ℝ → ℝ}
    (hQ : 0 < Q) (hτ : V / Q = 1) (h0 : cA 0 = 99 / 100)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt cA (Q⁻¹ • (-cA v * (1 - cA v))) (Icc 0 V) v) :
    cA V = 99 / (99 + Real.exp 1) ∧
    1 - cA V / (99 / 100) = (Real.exp 1 - 1) / (Real.exp 1 + 99) ∧
    1 - cA V / (99 / 100) < 17 / 1000 ∧
    (∀ x : ℝ, (x ∈ Icc 0 (99 / 100) ∧ 99 / 100 - x = x * (1 - x)) ↔ x = 9 / 10) ∧
    1 - (9 / 10 : ℝ) / (99 / 100) = 1 / 11 ∧ (9 / 100 : ℝ) < 1 / 11 ∧
    1 - cA V / (99 / 100) < 1 - (9 / 10) / (99 / 100) := by
  have hV : 0 ≤ V := by simpa [(div_eq_iff hQ.ne').mp hτ] using hQ.le
  have hfeeds : (99 / 100 + 1 / 100 : ℝ) = 1 := by norm_num
  have hout := outlet_eq_of_volume_balance (k := 1) (cBf := 1 / 100) hQ hV
    (by norm_num) (by norm_num) h0 (fun v hv ↦ by simpa only [neg_one_mul, hfeeds] using hc v hv)
  rw [hτ] at hout
  rw [hout]
  refine ⟨benchmark_pfrOutletA, benchmark_pfrConversion, benchmark_pfrConversion_lt, ?_,
    by norm_num, by norm_num, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, hbal⟩
      have h := cstr_balance_iff (k := 1) (cBf := 1 / 100) (τ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
      simpa only [benchmark_cstrOutletA] using h.mp (by simpa only [one_mul, hfeeds] using hbal)
    · rintro rfl
      norm_num [Set.mem_Icc]
  · simpa only [pfrConversion, cstrConversion, benchmark_cstrOutletA] using benchmark_conversion_lt

/-- For `A + B → 2B` at `k = 1` with feeds `(99/100, 1/100)`, suppose `Q > 0`, `V/Q = 1`,
`c 0 = 99/100`, and `Q * c'(v) = -c(v) * (1 - c(v))` within `[0, V]`. The plug-flow
conversion `1 - c V / (99/100)` is strictly less than the stirred-tank conversion. -/
theorem stirredTank_outperforms_plugFlow {Q V : ℝ} {c : ℝ → ℝ} (hQ : 0 < Q) (hτ : V / Q = 1)
    (h0 : c 0 = 99 / 100)
    (hc : ∀ v ∈ Icc 0 V, HasDerivWithinAt c (Q⁻¹ • (-c v * (1 - c v))) (Icc 0 V) v) :
    1 - c V / (99 / 100) < cstrConversion 1 (99 / 100) (1 / 100) 1 := by
  obtain ⟨_, _, _, _, _, _, hlt⟩ := stirredTank_outperforms_plugFlow_benchmark hQ hτ h0 hc
  simpa only [cstrConversion, benchmark_cstrOutletA] using hlt

/-- **A stirred tank outperforms a plug-flow reactor for autocatalysis, in residence time.**
For `A + B → 2B` with rate constant `1`, feeds `cAf = 99/100` and `cBf = 1/100`, and residence
time `1`, let `cA` be the plug-flow concentration of `A` as a function of residence time, with
`cA 0 = 99/100` and `cA'(τ) = -cA(τ) * (1 - cA(τ))` within `[0, 1]`; here `1 - cA` is the
concentration of `B`, since `cA + cB = cAf + cBf = 1`. Then the outlet is
`cA 1 = 99 / (99 + exp 1)`, the plug-flow conversion `1 - cA 1 / (99/100)` equals
`(exp 1 - 1) / (exp 1 + 99)` and is below `17/1000`; the stirred-tank balance
`99/100 - x = x * (1 - x)` has `x = 9/10` as its only root in `[0, 99/100]`, whose conversion is
`1/11`, above `9/100`; and the plug-flow conversion is strictly below the stirred-tank one.

Derived here from `stirredTank_outperforms_plugFlow_benchmark`, the same statement for a
profile in reactor volume, taken with unit flow and unit volume. -/
theorem stirredTank_outperforms_plugFlow_residenceTime {cA : ℝ → ℝ} (h0 : cA 0 = 99 / 100)
    (hc : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt cA (-cA τ * (1 - cA τ)) (Icc 0 1) τ) :
    cA 1 = 99 / (99 + Real.exp 1) ∧
    1 - cA 1 / (99 / 100) = (Real.exp 1 - 1) / (Real.exp 1 + 99) ∧
    1 - cA 1 / (99 / 100) < 17 / 1000 ∧
    (∀ x : ℝ, (x ∈ Icc 0 (99 / 100) ∧ 99 / 100 - x = x * (1 - x)) ↔ x = 9 / 10) ∧
    1 - (9 / 10 : ℝ) / (99 / 100) = 1 / 11 ∧ (9 / 100 : ℝ) < 1 / 11 ∧
    1 - cA 1 / (99 / 100) < 1 - (9 / 10) / (99 / 100) :=
  stirredTank_outperforms_plugFlow_benchmark one_pos (div_one 1) h0
    (fun τ hτ ↦ by simpa only [inv_one, one_smul] using hc τ hτ)

end Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
