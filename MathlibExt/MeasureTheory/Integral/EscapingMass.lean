/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

/-!
# Escape of mass on spaces of infinite measure

Counting measure sees a unit mass moving to the next integer. On the line, cutoffs supported
to the right of a moving endpoint can realize any sequence of nonnegative integral values.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- **Vanishing at each integer with counting integrals tending to one.**
On the natural numbers with counting measure there is a sequence of nonnegative integrable
real functions $f_n$ for which $f_n(k)\to0$ at every $k$, but $\int f_n$ tends to one.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 1,
p. 99, https://measure.axler.net/; the indices and points start at zero instead of one. -/
theorem exists_pointwise_zero_count_integrals_tendsto_one :
    ∃ f : ℕ → ℕ → ℝ, (∀ n, Integrable (f n) Measure.count) ∧ (∀ n k, 0 ≤ f n k) ∧
      (∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∫ k, f n k ∂Measure.count) atTop (𝓝 1) := by
  let f (n : ℕ) := ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))
  refine ⟨f, fun n ↦ (integrable_indicator_iff (measurableSet_singleton n)).mpr
    (integrableOn_const (by simp)), fun n k ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_, ?_⟩
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [f, hn.ne']
  · have hi (n : ℕ) : (∫ k, f n k ∂Measure.count) = 1 := by
      rw [show f n = _ from rfl, integral_indicator (measurableSet_singleton n), setIntegral_const]
      simp [Measure.real]
    simpa only [hi] using (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)))

private lemma bump_of_mass (a r : ℝ) (hr : 0 ≤ r) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
      EqOn g 0 (Iic a) ∧ (∫ x, g x) = r := by
  let A := Icc (a + 1) (a + 2 + r)
  have hd : Disjoint A (Iic a) := by
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    exact (lt_add_one a).not_ge (hx.1.trans hx')
  obtain ⟨f, h1, h0, hs, hb⟩ := exists_continuous_one_zero_of_isCompact
    (s := A) isCompact_Icc isClosed_Iic hd
  let M := ∫ x, f x
  have hf := f.continuous.integrable_of_hasCompactSupport hs (μ := volume)
  have hm : r + 1 ≤ M := calc
    r + 1 = ∫ _ in A, (1 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul, mul_one]
      ring
    _ = ∫ x in A, f x := (setIntegral_congr_fun measurableSet_Icc h1).symm
    _ ≤ M := setIntegral_le_integral hf (ae_of_all _ fun x ↦ (hb x).1)
  have hpos : 0 < M := by linarith
  have hratio : r / M ≤ 1 := (div_le_one hpos).mpr (by linarith)
  refine ⟨fun x ↦ r / M * f x, continuous_const.mul f.continuous, hs.mul_left, fun x ↦
    ⟨mul_nonneg (div_nonneg hr hpos.le) (hb x).1,
      (mul_le_mul_of_nonneg_right hratio (hb x).1).trans (by simpa using (hb x).2)⟩, ?_, ?_⟩
  · intro x hx
    simp [h0 hx]
  · rw [integral_const_mul]
    exact div_mul_cancel₀ _ hpos.ne'

/-- **Compactly supported escaping functions with prescribed integrals.**
For any sequence of finite nonnegative real numbers $r_n$, there are continuous functions
$g_n:\mathbb R\to[0,1]$ of compact support that vanish on $(-\infty,n]$ and have Lebesgue
integral exactly $r_n$ for each $n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 2,
p. 99, https://measure.axler.net/; arbitrary prescribed integrals and the restrictions on
the supports are derived here using compactly supported continuous cutoffs. -/
theorem exists_escaping_continuous_prescribed_integrals (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    ∃ f : ℕ → ℝ → ℝ, ∀ n, Continuous (f n) ∧ HasCompactSupport (f n) ∧
      (∀ x, f n x ∈ Icc (0 : ℝ) 1) ∧ EqOn (f n) 0 (Iic (n : ℝ)) ∧ (∫ x, f n x) = r n := by
  choose f hf using fun n : ℕ ↦ bump_of_mass n (r n) (hr n)
  exact ⟨f, hf⟩

/-- **Continuous unit-bounded functions can vanish pointwise while their integrals diverge.**
There are continuous functions $f_n:\mathbb R\to[0,1]$ with $f_n(x)\to0$ at each real $x$
whose Lebesgue integrals tend to positive infinity. Each function is integrable.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 2,
p. 99, https://measure.axler.net/; the example also has finite integral at every index. -/
theorem exists_continuous_pointwise_zero_integrals_tendsto_atTop :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n) ∧ Integrable (f n) ∧ ∀ x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧ Tendsto (fun n ↦ ∫ x, f n x) atTop atTop := by
  obtain ⟨f, h⟩ := exists_escaping_continuous_prescribed_integrals (fun n ↦ n)
    (fun n ↦ Nat.cast_nonneg n)
  refine ⟨f, fun n ↦ ⟨(h n).1, (h n).1.integrable_of_hasCompactSupport (h n).2.1, (h n).2.2.1⟩,
    fun x ↦ tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x] with n hn
    exact ((h n).2.2.2.1 hn).symm
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).congr fun n ↦ (h n).2.2.2.2.symm

end MeasureTheory
