/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.IrwinSeriesLeadingIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix reciprocal sums as complementary-moment series

Expanding the reciprocal kernel around `n + 1` gives an unconditionally
summable series of positive complementary-moment terms. This is Corollary 2 of
Burnol's *Measures for the Summation of Irwin Series*.
-/

namespace MetaMathlibExt

open MeasureTheory Set
open scoped ENNReal

private theorem irwinMeasure_Ico_pos (b d j : ℕ) (hb : 1 < b) (hd : d < b) :
    0 < irwinMeasure b d j hd (Ico (0 : ℝ) 1) := by
  let X : {X : List (Fin b) // X.count ⟨d, hd⟩ = j} :=
    ⟨List.replicate j ⟨d, hd⟩, by simp⟩
  have hx := normalizedStringValue_mem_Ico b hb X.1
  have hbR : (0 : ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb)
  have hAtom : 0 < stringAtom b X.1 (Ico (0 : ℝ) 1) := by
    simp only [stringAtom, smul_apply, Measure.dirac_apply_of_mem hx, smul_eq_mul, mul_one,
      stringWeight]
    exact ENNReal.ofReal_pos.mpr (zpow_pos hbR _)
  refine hAtom.trans_le ?_
  rw [irwinMeasure, Measure.sum_apply _ measurableSet_Ico]
  exact le_tsum (fun Y : {Y : List (Fin b) // Y.count ⟨d, hd⟩ = j} =>
    stringAtom b Y.1 (Ico (0 : ℝ) 1)) X

/-- **Prefix sums as complementary-moment series.** Let $b > 1$, let $d < b$ be a digit, let $n$
be a positive integer, let $k(n)$ be the number of occurrences of $d$ in the base-$b$ expansion
of $n$, and let $k \ge k(n)$. Write $v_{j;m} = \int_{[0,1)} (1 - x)^m \, d\mu_j(x)$ for the
complementary moments of the Irwin measure $\mu_j$. Then there is a real number $S$ such that
the reciprocals $1/N$ of the positive integers $N$ whose base-$b$ expansion begins with that of
$n$ and contains exactly $k$ occurrences of $d$ have sum $S$, and the series
$\sum_{m \ge 0} v_{k - k(n);m} / (n+1)^{m+1}$ also has sum $S$. Moreover every term
$v_{k - k(n);m} / (n+1)^{m+1}$ of this series is positive, and the series is summable.

Positivity plus summability renders the paper's phrase "positive series with geometric
convergence"; no explicit ratio is asserted.

Source: Jean-François Burnol, *Measures for the Summation of
Irwin Series*, INTEGERS 26 (2026), Article A11, Corollary 2. -/
public theorem leadingReciprocal_hasSum_complementaryMoments
    (b d : ℕ) (hb : 1 < b) (hd : d < b) (k n : ℕ)
    (hn : 0 < n) (hnk : digitCount b d n ≤ k) :
    ∃ S : ℝ,
      HasSum (leadingReciprocalTerm b d k n) S ∧
      HasSum
        (fun m : ℕ =>
          complementaryMoment b d (k - digitCount b d n) m hd /
            ((n : ℝ) + 1) ^ (m + 1)) S ∧
      (∀ m : ℕ, 0 <
        complementaryMoment b d (k - digitCount b d n) m hd /
          ((n : ℝ) + 1) ^ (m + 1)) ∧
      Summable (fun m : ℕ =>
        complementaryMoment b d (k - digitCount b d n) m hd /
          ((n : ℝ) + 1) ^ (m + 1)) := by
  let j := k - digitCount b d n
  let μ := (irwinMeasure b d j hd).restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure (irwinMeasure b d j hd) :=
    isFiniteMeasure_irwinMeasure_of_summable b d j hd (summable_stringWeight b d j hb hd)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hmem : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  let c : ℝ := (n : ℝ) + 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 1 < c := lt_add_of_pos_left 1 hnR
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hi0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have hiLt : c⁻¹ < 1 := by
    rwa [inv_eq_one_div, div_lt_one hc0]
  have hi : ‖c⁻¹‖ < 1 := by
    simpa only [Real.norm_of_nonneg hi0.le] using hiLt
  let F (m : ℕ) (x : ℝ) := c⁻¹ * ((1 - x) / c) ^ m
  let bound (m : ℕ) (_ : ℝ) := c⁻¹ * (c⁻¹) ^ m
  have hcont (m : ℕ) : Continuous (F m) := by dsimp [F]; fun_prop
  have hInt (m : ℕ) : Integrable (F m) μ :=
    (hcont m).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hRatio {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
      0 < (1 - x) / c ∧ (1 - x) / c ≤ c⁻¹ := by
    refine ⟨div_pos (sub_pos.mpr hx.2) hc0, ?_⟩
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ hx.1) hc0.le
  have hFpos (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 < F m x :=
    mul_pos hi0 (pow_pos (hRatio hx).1 _)
  have hlim : ∀ᵐ x ∂μ, HasSum (fun m => F m x) ((n : ℝ) + x)⁻¹ := by
    filter_upwards [hmem] with x hx
    have hq : ‖(1 - x) / c‖ < 1 := by
      rw [Real.norm_of_nonneg (hRatio hx).1.le]
      exact (hRatio hx).2.trans_lt hiLt
    have he : 1 - (1 - x) / c = ((n : ℝ) + x) / c := by
      apply (eq_div_iff hc0.ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hc0.ne']
      dsimp [c]
      ring
    have hsum := (hasSum_geometric_of_norm_lt_one hq).mul_left c⁻¹
    have hv : c⁻¹ * (1 - (1 - x) / c)⁻¹ = ((n : ℝ) + x)⁻¹ := by
      rw [he, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
    rw [hv] at hsum
    exact hsum
  have hs : HasSum (fun m => ∫ x, F m x ∂μ) (∫ x, ((n : ℝ) + x)⁻¹ ∂μ) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun m => (hInt m).aestronglyMeasurable) ?_ ?_ ?_ hlim
    · intro m
      filter_upwards [hmem] with x hx
      rw [Real.norm_of_nonneg (hFpos m hx).le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hRatio hx).1.le (hRatio hx).2 _) hi0.le
    · exact ae_of_all _ fun _ => (summable_geometric_of_norm_lt_one hi).mul_left _
    · change Integrable (fun _ : ℝ => ∑' i : ℕ, c⁻¹ * c⁻¹ ^ i) μ
      exact integrable_const _
  have hCoeff (m : ℕ) :
      (∫ x, F m x ∂μ) = complementaryMoment b d j m hd / c ^ (m + 1) := by
    have hf : F m = fun x => (c ^ (m + 1))⁻¹ * (1 - x) ^ m := by
      funext x
      dsimp only [F]
      rw [div_pow, pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hf, integral_const_mul]
    change _ * complementaryMoment b d j m hd = _
    rw [div_eq_mul_inv, mul_comm]
  have hμpos : 0 < μ (Ico (0 : ℝ) 1) := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ico, inter_self]
    exact irwinMeasure_Ico_pos b d j hb hd
  have hpos (m : ℕ) : 0 < complementaryMoment b d j m hd / c ^ (m + 1) := by
    rw [← hCoeff]
    refine (integral_pos_iff_support_of_nonneg_ae (hmem.mono fun x hx => (hFpos m hx).le)
      (hInt m)).2 (hμpos.trans_le (measure_mono ?_))
    intro x hx
    exact (hFpos m hx).ne'
  have hpref := integral_eq_leadingReciprocal_hasSum b d hb hd n j hn
  rw [show digitCount b d n + j = k from Nat.add_sub_of_le hnk] at hpref
  have hseries : HasSum (fun m => complementaryMoment b d j m hd / c ^ (m + 1))
      (∫ x, ((n : ℝ) + x)⁻¹ ∂μ) := by
    simpa only [hCoeff] using hs
  exact ⟨_, hpref, hseries, hpos, hseries.summable⟩

end MetaMathlibExt
