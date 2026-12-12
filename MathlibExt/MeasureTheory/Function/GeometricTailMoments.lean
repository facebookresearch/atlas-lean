/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Geometrically spaced tail tests for moments

The weighted sum of the strict level tests at a point is a finite geometric sum. It controls
the function above the first tested level; below that level a separate integral is necessary
unless some other hypothesis, such as finite total mass, already controls it.
-/

public section

open MeasureTheory Set Filter Finset
open scoped NNReal ENNReal

namespace MeasureTheory

private noncomputable def tailStep (r u : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  if r ^ (n + 1) < u then ↑(r ^ (n + 1)) else 0

private lemma tailStep_bounds {r : ℝ≥0} (hr : 1 < r) (u : ℝ≥0) :
    (∑' n, tailStep r u n) ≤ ↑(r / (r - 1)) * (u : ℝ≥0∞) ∧
      (r < u → (u : ℝ≥0∞) ≤ r * ∑' n, tailStep r u n) := by
  classical
  by_cases hu : u ≤ r
  · have hz (n : ℕ) : tailStep r u n = 0 := by
      have ht : u ≤ r ^ (n + 1) := hu.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hr.le (show 1 ≤ n + 1 by omega))
      simp [tailStep, not_lt.mpr ht]
    simpa only [hz, tsum_zero, zero_le, true_and] using (fun h ↦ (hu.not_gt h).elim)
  have hex : ∃ k : ℕ, u ≤ r ^ (k + 1) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt u hr
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ hr.le (by omega))⟩
  let N := Nat.find hex
  have hN : u ≤ r ^ (N + 1) := Nat.find_spec hex
  have hp : 0 < N := Nat.pos_of_ne_zero fun he ↦ hu (by simpa [he] using hN)
  have hlo {n : ℕ} (hn : n < N) : r ^ (n + 1) < u := lt_of_not_ge (Nat.find_min hex hn)
  have hpre : N - 1 + 1 = N := by omega
  have hl : r ^ N < u := hpre ▸ hlo (n := N - 1) (by omega)
  have hsum : (∑' n, tailStep r u n) = ↑(∑ n ∈ range N, r ^ (n + 1)) := by
    rw [ENNReal.ofNNReal_finsetSum, tsum_eq_sum (s := range N)]
    · exact sum_congr rfl fun n hn ↦ ite_eq_left (hlo (mem_range.mp hn))
    · intro n hn
      have hle : u ≤ r ^ (n + 1) := hN.trans (pow_le_pow_right₀ hr.le
        (Nat.succ_le_succ (le_of_not_gt fun h ↦ hn (mem_range.mpr h))))
      exact ite_eq_right hle.not_gt
  constructor
  · rw [hsum, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    simp_rw [pow_succ']; rw [← mul_sum, geom_sum_of_one_lt hr]
    calc r * ((r ^ N - 1) / (r - 1)) ≤ r * (u / (r - 1)) := by
           gcongr; exact (tsub_le_self).trans hl.le
         _ = r / (r - 1) * u := by simp only [div_eq_mul_inv]; ac_rfl
  · intro _
    have hlast : tailStep r u (N - 1) = (r ^ N : ℝ≥0) := by simp [tailStep, hpre, hl]
    calc (u : ℝ≥0∞) ≤ ↑(r ^ (N + 1)) := ENNReal.coe_le_coe.mpr hN
         _ = (r : ℝ≥0∞) * tailStep r u (N - 1) := by rw [hlast, pow_succ', ENNReal.coe_mul]
         _ ≤ _ := by gcongr; exact le_tsum (tailStep r u) _

/-- **Geometric tail masses and the low-value integral characterize finite mass.**
Let $f$ be an almost everywhere measurable finite nonnegative function on a measure space and
fix $r>1$. Its integral is finite exactly when its integral over $\{f\le r\}$ is finite
and $\sum_{k\ge1}r^k\mu\{f>r^k\}$ is finite. No finiteness assumption on the measure is needed.

Source: derived here. The dyadic $L^p$ test for finite measures is posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.15,
p. 157, https://bass.math.uconn.edu/. The arbitrary ratio and separate low-value condition
are proved here. -/
theorem lintegral_lt_top_iff_geometric_tails {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0} (hf : AEMeasurable f μ) {r : ℝ≥0} (hr : 1 < r) :
    (∫⁻ x, (f x : ℝ≥0∞) ∂μ) < ∞ ↔ (∫⁻ x in {x | f x ≤ r}, (f x : ℝ≥0∞) ∂μ) < ∞ ∧
      (∑' n : ℕ, (r : ℝ≥0∞) ^ (n + 1) * μ {x | r ^ (n + 1) < f x}) < ∞ := by
  let F (n : ℕ) (x : X) := tailStep r (f x) n
  have he (n : ℕ) : F n = {x | r ^ (n + 1) < f x}.indicator (fun _ ↦ (r : ℝ≥0∞) ^ (n + 1)) := by
    classical
    funext x; simp only [F, tailStep, indicator_apply, mem_ofPred_eq, ENNReal.coe_pow]
  have hset (n : ℕ) : NullMeasurableSet {x | r ^ (n + 1) < f x} μ :=
    nullMeasurableSet_lt aemeasurable_const hf
  have hm (n : ℕ) : AEMeasurable (F n) μ := he n ▸ aemeasurable_const.indicator₀ (hset n)
  have ht : (∫⁻ x, ∑' n, F n x ∂μ) =
      ∑' n : ℕ, (r : ℝ≥0∞) ^ (n + 1) * μ {x | r ^ (n + 1) < f x} := by
    rw [lintegral_tsum hm]
    exact tsum_congr fun n ↦ by rw [he, lintegral_indicator₀ (hset n), setLIntegral_const]
  rw [← ht]
  constructor
  · intro h
    refine ⟨(setLIntegral_le_lintegral _ _).trans_lt h, ?_⟩
    apply lt_of_le_of_lt (lintegral_mono fun x ↦ (tailStep_bounds hr (f x)).1)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  · rintro ⟨hsmall, htail⟩
    let s := {x | f x ≤ r}
    have hs : NullMeasurableSet s μ := nullMeasurableSet_le hf aemeasurable_const
    rw [← lintegral_add_compl₀ _ hs]
    apply ENNReal.add_lt_top.mpr ⟨hsmall, ?_⟩
    have hh : ∀ᵐ x ∂μ.restrict sᶜ, (f x : ℝ≥0∞) ≤ (r : ℝ≥0∞) * ∑' n, F n x :=
      (ae_restrict_mem₀ hs.compl).mono fun x hx ↦ (tailStep_bounds hr (f x)).2 (lt_of_not_ge hx)
    apply (lintegral_mono_ae hh).trans_lt
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((setLIntegral_le_lintegral _ _).trans_lt htail)

/-- **On a finite measure space, strict dyadic tails characterize finite positive moments.**
Suppose $p>0$, the measure is finite, and $f$ is almost everywhere strongly measurable with
values in a normed abelian group. Then $f\in L^p$ exactly when the sum over $k=1,2,\ldots$ of
$2^{kp}\mu\{x:\|f(x)\|>2^k\}$ is finite. In particular the first tested threshold is two.

Source: the finite-measure criterion for $1\le p<\infty$ is posed as an exercise in Richard F.
Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.15, p. 157,
https://bass.math.uconn.edu/. The extension to all $p>0$ and the normed-group formulation
are derived here. -/
theorem memLp_iff_dyadic_strict_tail_sum_lt_top {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) μ ↔
      (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1)) ^ p * μ {x | (2 : ℝ) ^ (n + 1) < ‖f x‖}) < ∞ := by
  let u (x : X) := ‖f x‖₊ ^ p
  let r := (2 : ℝ≥0) ^ p
  have hu : AEMeasurable u μ := hf.nnNorm.aemeasurable.pow_const p
  have hr : 1 < r := NNReal.one_lt_rpow (by norm_num) hp
  have he (k : ℕ) : r ^ k = ((2 : ℝ≥0) ^ k) ^ p := by
    rw [← NNReal.rpow_natCast_mul, mul_comm, NNReal.rpow_mul_natCast]
  have hs (k : ℕ) : {x | r ^ k < u x} = {x | (2 : ℝ) ^ k < ‖f x‖} := by
    ext x
    change r ^ k < ‖f x‖₊ ^ p ↔ _
    rw [he, NNReal.rpow_lt_rpow_iff hp]
    change (2 : ℝ≥0) ^ k < ‖f x‖₊ ↔ (2 : ℝ) ^ k < ‖f x‖
    exact_mod_cast Iff.rfl
  have hc (k : ℕ) : (r : ℝ≥0∞) ^ k = ((2 : ℝ≥0∞) ^ k) ^ p := by
    rw [← ENNReal.coe_pow, he, ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  have hsmall : (∫⁻ x in {x | u x ≤ r}, (u x : ℝ≥0∞) ∂μ) < ∞ := by
    have hle := setLIntegral_mono (μ := μ) (s := {x | u x ≤ r}) measurable_const
      (fun x hx ↦ ENNReal.coe_le_coe.mpr (show u x ≤ r from hx))
    apply hle.trans_lt
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp [hp])
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
  have hval (x : X) : (u x : ℝ≥0∞) = ‖f x‖ₑ ^ p := ENNReal.coe_rpow_of_nonneg _ hp.le
  simp_rw [← hval]
  simpa only [hs, hc, hsmall, true_and] using lintegral_lt_top_iff_geometric_tails hu hr

end MeasureTheory
