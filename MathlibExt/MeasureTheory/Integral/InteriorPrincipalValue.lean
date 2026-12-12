/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Finite-interval Cauchy principal values

The principal value uses equal cutoff radii on both sides. Doubling the right radius changes
the limit for the reciprocal. All integrals away from the cut are ordinary interval integrals.
-/

public section

open Set Filter Topology MeasureTheory Real

namespace intervalIntegral

/-- **Cauchy principal value at an interior point of a finite interval.**
A real function $f$ has principal value $L$ on $[a,b]$ at $c$ if $a<c<b$, the integrals on
$[a,c-\varepsilon]$ and $[c+\varepsilon,b]$ exist for every sufficiently small positive
$\varepsilon$, and their sum tends to $L$ as $\varepsilon\downarrow0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, p.
225. Lebl gives the symmetric-cutoff definition preceding Exercise 5.5.13. Using interval Lebesgue
integrals and requiring integrability only for sufficiently small positive cutoffs are adaptations
derived here. -/
@[expose] def HasInteriorPrincipalValue (f : ℝ → ℝ) (a c b L : ℝ) : Prop :=
  a < c ∧ c < b ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable f volume a (c - ε) ∧
    IntervalIntegrable f volume (c + ε) b) ∧ Tendsto (fun ε =>
      (∫ x in a..(c - ε), f x) + ∫ x in (c + ε)..b, f x) (𝓝[>] 0) (𝓝 L)

private theorem inv_int {a b : ℝ} (h : 0 ∉ (uIcc a b)) : IntervalIntegrable (fun x : ℝ => x⁻¹)
    volume a b := (continuousOn_inv₀.mono (fun _ hx he => h (he ▸ hx))).intervalIntegrable

private theorem cut_pos (q : ℝ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    (∫ x in (-1 : ℝ)..(-ε), x⁻¹) + (∫ x in (q * ε)..1, x⁻¹) = -log q := by
  rw [integral_inv_of_neg (by norm_num) (neg_lt_zero.mpr he),
    integral_inv_of_pos (mul_pos hq he) one_pos]
  rw [log_div one_ne_zero (mul_ne_zero hq.ne' he.ne'), log_mul hq.ne' he.ne']
  simp

/-- **Symmetric and asymmetric truncations of the reciprocal.**
The principal value of $1/x$ on $[-1,1]$ at zero is zero. If instead the left cutoff is
$-\varepsilon$ and the right cutoff is $2\varepsilon$, the integrals sum to a limit of
$-\log 2$, which is nonzero.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.13(a,b), p. 225. Lebl gives
the two cutoff prescriptions and asks for the limits; their values zero and minus log two are
derived here. -/
theorem principalValue_inv_and_doubled_cut :
    HasInteriorPrincipalValue (fun x => x⁻¹) (-1) 0 1 0 ∧
    Tendsto (fun ε : ℝ => (∫ x in (-1 : ℝ)..(-ε), x⁻¹) + ∫ x in (2 * ε)..1, x⁻¹)
      (𝓝[>] 0) (𝓝 (-log 2)) ∧ -log 2 ≠ 0 := by
  refine ⟨⟨by norm_num, zero_lt_one, ?_, ?_⟩, ?_, neg_ne_zero.mpr (log_pos (by norm_num)).ne'⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    simp only [zero_sub, zero_add]
    exact ⟨inv_int (notMem_uIcc_of_gt (by norm_num) (neg_lt_zero.mpr he)),
      inv_int (notMem_uIcc_of_lt he zero_lt_one)⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    simpa using (cut_pos 1 zero_lt_one ε he).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    exact (cut_pos 2 (by norm_num) ε he).symm

/-- **The principal value agrees with the integral for an interval-integrable function.**
For $a<c<b$, if a real function $f$ is integrable on $[a,b]$, its principal value at $c$ is
$\int_a^b f$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.13(c), p. 225; interval
Lebesgue integrability suffices here. -/
theorem principalValue_of_intervalIntegrable {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hf : IntervalIntegrable f volume a b) :
    HasInteriorPrincipalValue f a c b (∫ x in a..b, f x) := by
  let P (t : ℝ) := ∫ x in a..t, f x
  have hc : (uIcc a b) ∈ 𝓝 c := by rw [uIcc_of_le (hac.trans hcb).le]; exact Icc_mem_nhds hac hcb
  have hP : ContinuousAt P c := (continuousOn_primitive_interval' hf left_mem_uIcc).continuousAt hc
  have hid := (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have h₁ : Tendsto (fun ε : ℝ => c - ε) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hid
  have h₂ : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hid
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c - ε ∈ uIcc a b ∧ c + ε ∈ uIcc a b :=
    (h₁.eventually hc).and (h₂.eventually hc)
  refine ⟨hac, hcb, ?_, ?_⟩
  · filter_upwards [hmem] with ε h using ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc h.1),
      hf.mono_set (uIcc_subset_uIcc h.2 right_mem_uIcc)⟩
  · have ht := (hP.tendsto.comp h₁).add ((tendsto_const_nhds (x := P b)).sub (hP.tendsto.comp h₂))
    rw [add_sub_cancel] at ht
    apply ht.congr'
    filter_upwards [hmem] with ε h
    have H := integral_add_adjacent_intervals (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc h.2))
      (hf.mono_set (uIcc_subset_uIcc h.2 right_mem_uIcc))
    dsimp [P, Function.comp_def]
    linarith

/-- **The principal value of an odd function on the symmetric unit interval.**
Let $f$ be odd on $[-1,1]$. If $f$ is integrable on both truncated intervals for all sufficiently
small positive cutoffs, then its principal value at the origin is zero.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.13(d), p. 225; eventual
Lebesgue integrability of the truncated pieces suffices here. -/
theorem principalValue_of_odd {f : ℝ → ℝ} (ho : ∀ x ∈ Icc (-1 : ℝ) 1, f (-x) = -f x)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable f volume (-1) (-ε) ∧
      IntervalIntegrable f volume ε 1) : HasInteriorPrincipalValue f (-1) 0 1 0 := by
  refine ⟨by norm_num, zero_lt_one, by simpa using hi, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (a := (1 : ℝ)) zero_lt_one] with ε hε
  simp only [zero_add, zero_sub]
  rw [← integral_comp_neg (a := ε) (b := 1)]
  have he : EqOn (fun x => f (-x)) (fun x => -f x) (uIcc ε 1) := by
    rw [uIcc_of_le hε.2.le]
    exact fun x hx => ho x ⟨by linarith [hε.1, hx.1], hx.2⟩
  rw [integral_congr he, integral_neg, neg_add_cancel]

private theorem split_quotient {f : ℝ → ℝ} {a b : ℝ} (hn : 0 ∉ uIcc a b)
    (hg : IntervalIntegrable (dslope f 0) volume a b) :
    (∫ x in a..b, f x / x) = (∫ x in a..b, dslope f 0 x) + f 0 * ∫ x in a..b, x⁻¹ := by
  have he : EqOn (fun x => f x / x) (fun x => dslope f 0 x + f 0 * x⁻¹) (uIcc a b) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hn (h ▸ hx)
    change f x / x = dslope f 0 x + f 0 * x⁻¹
    rw [dslope_of_ne _ hx0, slope_def_field]
    simp only [sub_zero, div_eq_mul_inv, sub_mul, sub_add_cancel]
  rw [integral_congr he, integral_add hg ((inv_int hn).const_mul _), integral_const_mul]

/-- **A differentiable numerator gives a finite principal value for division by the variable.**
If a real function $f$ is continuous on $[-1,1]$ and differentiable at zero, then the principal
value of $f(x)/x$ at zero on that interval exists.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, Exercise 5.5.13(e), p. 225. -/
theorem exists_principalValue_div_of_differentiableAt {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (-1) 1)) (hd : DifferentiableAt ℝ f 0) :
    ∃ L, HasInteriorPrincipalValue (fun x => f x / x) (-1) 0 1 L := by
  have hg := (continuousOn_dslope (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).mpr
    ⟨hc, hd⟩
  have hi : IntervalIntegrable (dslope f 0) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hg
  obtain ⟨_, _, hpieces, hlim⟩ := principalValue_of_intervalIntegrable (c := 0)
    (by norm_num) zero_lt_one hi
  simp only [zero_sub, zero_add] at hpieces hlim
  refine ⟨∫ x in (-1 : ℝ)..1, dslope f 0 x, by norm_num, zero_lt_one, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (a := (1 : ℝ)) zero_lt_one] with ε hε
    simp only [zero_sub, zero_add]
    have hi' {a b : ℝ} (hs : uIcc a b ⊆ Icc (-1) 1) (hn : 0 ∉ uIcc a b) :
        IntervalIntegrable (fun x => f x / x) volume a b :=
      ((hc.mono hs).div continuousOn_id (fun _ hx he => hn (he ▸ hx))).intervalIntegrable
    constructor
    · apply hi' _ (notMem_uIcc_of_gt (by norm_num) (neg_lt_zero.mpr hε.1))
      rw [uIcc_of_le (by linarith [hε.2] : -1 ≤ -ε)]
      exact Icc_subset_Icc le_rfl (by linarith [hε.1])
    · apply hi' _ (notMem_uIcc_of_lt hε.1 zero_lt_one)
      rw [uIcc_of_le hε.2.le]
      exact Icc_subset_Icc (by linarith [hε.1]) le_rfl
  · simp only [zero_sub, zero_add]
    apply hlim.congr'
    filter_upwards [hpieces, self_mem_nhdsWithin] with ε hp (hε : 0 < ε)
    rw [split_quotient (notMem_uIcc_of_gt (by norm_num) (neg_lt_zero.mpr hε)) hp.1,
      split_quotient (notMem_uIcc_of_lt hε zero_lt_one) hp.2]
    have h := cut_pos 1 zero_lt_one ε hε
    simp only [one_mul, log_one, neg_zero] at h
    linear_combination -(f 0) * h

end intervalIntegral
