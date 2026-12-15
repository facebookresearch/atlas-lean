/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.Monotone

/-!
# Riemann sums of a kernel with monotone tails

Draft. For a continuous kernel `G ≥ 0` that is monotone on `(-∞, -R]` and antitone on `[R, ∞)`
with `∫ G(y) e^{L|y|} dy < ∞`, the Riemann sums `∑_{ℓ ∈ s} h G(h ℓ) e^{L |h ℓ|}` over finite sets
of integers are bounded uniformly in the step `0 < h ≤ 1`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Set

namespace Riemann

/-- Integrals over disjoint cells of a nonnegative integrable function add up to at most its
integral. -/
theorem sum_cell_integral_le {F : ℝ → ℝ} (hF0 : ∀ y, 0 ≤ F y) (hF : Integrable F)
    {h : ℝ} (hh : 0 < h) (a : ℝ) (s : Finset ℤ) :
    ∑ ℓ ∈ s, ∫ y in Ico (h * ℓ + a) (h * ℓ + a + h), F y ≤ ∫ y, F y := by
  have hdisj : Set.Pairwise (s : Set ℤ)
      (Function.onFun Disjoint fun ℓ : ℤ => Ico (h * ℓ + a) (h * ℓ + a + h)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.2 fun y hy1 hy2 => ?_
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      have : h * i + a + h ≤ h * j + a := by nlinarith
      linarith [hy1.2, hy2.1]
    · refine Set.disjoint_left.2 fun y hy1 hy2 => ?_
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      have : h * j + a + h ≤ h * i + a := by nlinarith
      linarith [hy1.1, hy2.2]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ico) hdisj
    (fun _ _ => hF.integrableOn)]
  exact setIntegral_le_integral hF (Filter.Eventually.of_forall hF0)

theorem volume_real_Ico {a b : ℝ} (hab : a ≤ b) : volume.real (Ico a b) = b - a := by
  rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- A right-tail term is dominated by the integral over the cell to its left. -/
theorem right_term_le {G : ℝ → ℝ} {R L h a : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hR : 0 ≤ R)
    (hG : AntitoneOn G (Ici R)) (hG0 : ∀ y, 0 ≤ G y)
    (hint : Integrable fun y => G y * Real.exp (L * |y|)) (ha : R ≤ a - h) :
    h * (G a * Real.exp (L * |a|)) ≤
      Real.exp (L * h) * ∫ y in Ico (a - h) a, G y * Real.exp (L * |y|) := by
  have hcell : ∀ y ∈ Ico (a - h) a, G a * Real.exp (L * |a|) ≤
      Real.exp (L * h) * (G y * Real.exp (L * |y|)) := by
    intro y hy
    have hRy : R ≤ y := ha.trans hy.1
    have hy0 : 0 ≤ y := hR.trans hRy
    have hGa : G a ≤ G y := hG (mem_Ici.2 hRy) (mem_Ici.2 (hRy.trans hy.2.le)) hy.2.le
    have hexp : Real.exp (L * |a|) ≤ Real.exp (L * h) * Real.exp (L * |y|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [abs_of_nonneg (hy0.trans hy.2.le), abs_of_nonneg hy0]
      nlinarith [hy.1]
    calc G a * Real.exp (L * |a|) ≤ G y * (Real.exp (L * h) * Real.exp (L * |y|)) :=
          mul_le_mul hGa hexp (Real.exp_pos _).le (hG0 y)
      _ = Real.exp (L * h) * (G y * Real.exp (L * |y|)) := by ring
  rw [← integral_const_mul]
  have hc : h * (G a * Real.exp (L * |a|)) =
      ∫ _y in Ico (a - h) a, G a * Real.exp (L * |a|) := by
    rw [setIntegral_const, volume_real_Ico (by linarith), smul_eq_mul]; ring
  rw [hc]
  exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.const_mul _).integrableOn
    measurableSet_Ico hcell

/-- A left-tail term is dominated by the integral over the cell to its right. -/
theorem left_term_le {G : ℝ → ℝ} {R L h a : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hR : 0 ≤ R)
    (hG : MonotoneOn G (Iic (-R))) (hG0 : ∀ y, 0 ≤ G y)
    (hint : Integrable fun y => G y * Real.exp (L * |y|)) (ha : a + h ≤ -R) :
    h * (G a * Real.exp (L * |a|)) ≤
      Real.exp (L * h) * ∫ y in Ico a (a + h), G y * Real.exp (L * |y|) := by
  have hcell : ∀ y ∈ Ico a (a + h), G a * Real.exp (L * |a|) ≤
      Real.exp (L * h) * (G y * Real.exp (L * |y|)) := by
    intro y hy
    have hyR : y ≤ -R := hy.2.le.trans ha
    have hy0 : y ≤ 0 := hyR.trans (neg_nonpos.2 hR)
    have hGa : G a ≤ G y := hG (mem_Iic.2 (hy.1.trans hyR)) (mem_Iic.2 hyR) hy.1
    have hexp : Real.exp (L * |a|) ≤ Real.exp (L * h) * Real.exp (L * |y|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [abs_of_nonpos (hy.1.trans hy0), abs_of_nonpos hy0]
      nlinarith [hy.2]
    calc G a * Real.exp (L * |a|) ≤ G y * (Real.exp (L * h) * Real.exp (L * |y|)) :=
          mul_le_mul hGa hexp (Real.exp_pos _).le (hG0 y)
      _ = Real.exp (L * h) * (G y * Real.exp (L * |y|)) := by ring
  rw [← integral_const_mul]
  have hc : h * (G a * Real.exp (L * |a|)) =
      ∫ _y in Ico a (a + h), G a * Real.exp (L * |a|) := by
    rw [setIntegral_const, volume_real_Ico (by linarith), smul_eq_mul]; ring
  rw [hc]
  exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.const_mul _).integrableOn
    measurableSet_Ico hcell

/-- **Uniform bound on the Riemann sums.** -/
theorem exists_sum_le {G : ℝ → ℝ} (hGc : Continuous G) (hG0 : ∀ y, 0 ≤ G y) {R L : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hGr : AntitoneOn G (Ici R)) (hGl : MonotoneOn G (Iic (-R)))
    (hint : Integrable fun y => G y * Real.exp (L * |y|)) :
    ∃ C, ∀ h, 0 < h → h ≤ 1 → ∀ s : Finset ℤ,
      ∑ ℓ ∈ s, h * (G (h * ℓ) * Real.exp (L * |h * ℓ|)) ≤ C := by
  obtain ⟨Gm, hGm⟩ := (isCompact_Icc (a := -R - 1) (b := R + 1)).exists_bound_of_continuousOn
    hGc.continuousOn
  set I := ∫ y, G y * Real.exp (L * |y|)
  have hF0 : ∀ y, 0 ≤ G y * Real.exp (L * |y|) := fun y => mul_nonneg (hG0 y) (Real.exp_pos _).le
  refine ⟨(2 * R + 3) * (|Gm| * Real.exp (L * (R + 1))) + 2 * (Real.exp L * I),
    fun h hh h1 s => ?_⟩
  have hI : 0 ≤ I := integral_nonneg hF0
  have heL : Real.exp (L * h) ≤ Real.exp L :=
    Real.exp_le_exp.2 (by nlinarith)
  set term : ℤ → ℝ := fun ℓ => h * (G (h * ℓ) * Real.exp (L * |h * ℓ|))
  -- Right tail.
  have hright : ∑ ℓ ∈ s.filter (fun ℓ : ℤ => R + h ≤ h * ℓ), term ℓ ≤ Real.exp L * I := by
    calc ∑ ℓ ∈ s.filter (fun ℓ : ℤ => R + h ≤ h * ℓ), term ℓ
        ≤ ∑ ℓ ∈ s.filter (fun ℓ : ℤ => R + h ≤ h * ℓ), Real.exp (L * h) *
            ∫ y in Ico (h * ℓ + -h) (h * ℓ + -h + h), G y * Real.exp (L * |y|) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓ' := (Finset.mem_filter.1 hℓ).2
          have := right_term_le hL hh hR hGr hG0 hint (a := h * ℓ) (by linarith)
          rw [show h * (ℓ : ℝ) + -h + h = h * ℓ by ring, ← sub_eq_add_neg]
          exact this
      _ = Real.exp (L * h) * ∑ ℓ ∈ s.filter (fun ℓ : ℤ => R + h ≤ h * ℓ),
            ∫ y in Ico (h * ℓ + -h) (h * ℓ + -h + h), G y * Real.exp (L * |y|) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp L * I := mul_le_mul heL (sum_cell_integral_le hF0 hint hh _ _)
          (Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Ico fun y _ => hF0 y)
          (Real.exp_pos _).le
  -- Left tail.
  have hleft : ∑ ℓ ∈ (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter
      (fun ℓ : ℤ => h * ℓ + h ≤ -R), term ℓ ≤ Real.exp L * I := by
    calc ∑ ℓ ∈ (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter
          (fun ℓ : ℤ => h * ℓ + h ≤ -R), term ℓ
        ≤ ∑ ℓ ∈ (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter
            (fun ℓ : ℤ => h * ℓ + h ≤ -R), Real.exp (L * h) *
            ∫ y in Ico (h * ℓ + 0) (h * ℓ + 0 + h), G y * Real.exp (L * |y|) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓ' := (Finset.mem_filter.1 hℓ).2
          have := left_term_le hL hh hR hGl hG0 hint (a := h * ℓ) hℓ'
          rw [add_zero]
          exact this
      _ = Real.exp (L * h) * ∑ ℓ ∈ (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter
            (fun ℓ : ℤ => h * ℓ + h ≤ -R),
            ∫ y in Ico (h * ℓ + 0) (h * ℓ + 0 + h), G y * Real.exp (L * |y|) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp L * I := mul_le_mul heL (sum_cell_integral_le hF0 hint hh _ _)
          (Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Ico fun y _ => hF0 y)
          (Real.exp_pos _).le
  -- Middle.
  have hmid : ∑ ℓ ∈ (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter
      (fun ℓ : ℤ => ¬ h * ℓ + h ≤ -R), term ℓ ≤
      (2 * R + 3) * (|Gm| * Real.exp (L * (R + 1))) := by
    set m := (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ)).filter (fun ℓ : ℤ => ¬ h * ℓ + h ≤ -R)
    set F : ℝ → ℝ := (Icc (-R - 1) (R + 2)).indicator fun _ => 1
    have hF0' : ∀ y, 0 ≤ F y := fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    have hFi : Integrable F := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hcount : ∑ ℓ ∈ m, h ≤ 2 * R + 3 := by
      have h1 := sum_cell_integral_le hF0' hFi hh 0 m
      have h2 : ∫ y, F y = 2 * R + 3 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      have h3 : ∀ ℓ ∈ m, ∫ y in Ico (h * ℓ + 0) (h * ℓ + 0 + h), F y = h := by
        intro ℓ hℓ
        have hℓ1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2
        have hℓ2 := (Finset.mem_filter.1 hℓ).2
        push Not at hℓ1 hℓ2
        rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (1 : ℝ)) fun y hy => by
          simp only [F]
          rw [indicator_of_mem (show y ∈ Icc (-R - 1) (R + 2) from
            ⟨by linarith [hy.1], by linarith [hy.2]⟩)]]
        rw [setIntegral_const, volume_real_Ico (by linarith), smul_eq_mul, mul_one]
        ring
      rw [Finset.sum_congr rfl h3, h2] at h1
      exact h1
    calc ∑ ℓ ∈ m, term ℓ ≤ ∑ ℓ ∈ m, h * (|Gm| * Real.exp (L * (R + 1))) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓ1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2
          have hℓ2 := (Finset.mem_filter.1 hℓ).2
          push Not at hℓ1 hℓ2
          have hmem : h * (ℓ : ℝ) ∈ Icc (-R - 1) (R + 1) := ⟨by linarith, by linarith⟩
          have hG1 : G (h * ℓ) ≤ |Gm| := by
            have := hGm _ hmem
            rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)] at this
            exact this.trans (le_abs_self _)
          have hE : Real.exp (L * |h * ℓ|) ≤ Real.exp (L * (R + 1)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hmem.1],
              hmem.2⟩) hL)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hG1 hE (Real.exp_pos _).le
            (abs_nonneg _)) hh.le
      _ = (∑ ℓ ∈ m, h) * (|Gm| * Real.exp (L * (R + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * R + 3) * (|Gm| * Real.exp (L * (R + 1))) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun ℓ : ℤ => R + h ≤ h * ℓ),
    ← Finset.sum_filter_add_sum_filter_not (s.filter (fun ℓ : ℤ => ¬ R + h ≤ h * ℓ))
      (fun ℓ : ℤ => h * ℓ + h ≤ -R)]
  linarith

end Riemann

end WantedExt.Biology.HamiltonJacobiLimitWanted
