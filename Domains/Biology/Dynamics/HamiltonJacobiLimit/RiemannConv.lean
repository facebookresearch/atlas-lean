/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Riemann
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convergence of Riemann sums of a continuous function

Draft. For a continuous `F` and `R > 0`, the sums `∑ h F(h ℓ)` over the integers `ℓ` with
`h ℓ ∈ [-R, R)` converge to `∫_{-R}^{R} F` as `h → 0⁺`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Set Filter Topology

namespace RiemannConv

/-- The integers `ℓ` with `h ℓ ∈ [-R, R)`. -/
noncomputable def window (h R : ℝ) : Finset ℤ := Finset.Ico ⌈-R / h⌉ ⌈R / h⌉

theorem mem_window {h R : ℝ} (hh : 0 < h) {ℓ : ℤ} :
    ℓ ∈ window h R ↔ -R ≤ h * ℓ ∧ h * ℓ < R := by
  rw [window, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hh, lt_div_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith [mul_comm h (ℓ : ℝ)]

/-- The cells of the window cover `[-R + h, R - h]` and lie in `[-R, R + h]`. -/
theorem cell_subset {h R : ℝ} (hh : 0 < h) {ℓ : ℤ} (hℓ : ℓ ∈ window h R) :
    Ico (h * ℓ) (h * ℓ + h) ⊆ Icc (-R) (R + h) := by
  rw [mem_window hh] at hℓ
  intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem sum_sub_integral_le {F : ℝ → ℝ} (hFc : Continuous F) {h R ε : ℝ} (hh : 0 < h)
    (hF : ∀ y y', y ∈ Icc (-R) (R + h) → y' ∈ Icc (-R) (R + h) → |y - y'| ≤ h →
      |F y - F y'| ≤ ε) (ℓ : ℤ) (hℓ : ℓ ∈ window h R) :
    |h * F (h * ℓ) - ∫ y in (h * ℓ)..(h * ℓ + h), F y| ≤ h * ε := by
  have hc := cell_subset hh hℓ
  have hab : h * ℓ ≤ h * ℓ + h := by linarith
  rw [intervalIntegral.integral_of_le hab]
  have hFi : IntegrableOn F (Ioc (h * ℓ) (h * ℓ + h)) := hFc.integrableOn_Ioc
  have hvol : volume.real (Ioc (h * ℓ) (h * ℓ + h)) = h := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have : h * F (h * ℓ) = ∫ _y in Ioc (h * ℓ) (h * ℓ + h), F (h * ℓ) := by
    rw [setIntegral_const, hvol, smul_eq_mul]
  rw [this, ← integral_sub (integrableOn_const (by simp)) hFi]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y in Ioc (h * ℓ) (h * ℓ + h), |F (h * ℓ) - F y| ≤ ∫ _y in Ioc (h * ℓ) (h * ℓ + h), ε :=
        setIntegral_mono_on ((integrableOn_const (by simp)).sub hFi).abs
          (integrableOn_const (by simp)) measurableSet_Ioc fun y hy => by
          obtain ⟨hl1, hl2⟩ := (mem_window hh).1 hℓ
          have hℓy : h * ℓ ∈ Icc (-R) (R + h) := ⟨hl1, by linarith⟩
          have hy' : y ∈ Icc (-R) (R + h) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          exact hF _ _ hℓy hy' (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    _ = h * ε := by rw [setIntegral_const, hvol, smul_eq_mul]

theorem sum_cells_eq {F : ℝ → ℝ} (hF : Continuous F) (h : ℝ) (a b : ℤ) (hab : a ≤ b) :
    ∑ ℓ ∈ Finset.Ico a b, ∫ y in (h * ℓ)..(h * ℓ + h), F y = ∫ y in (h * a)..(h * b), F y := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ≤ a + (n : ℤ) := by omega
    rw [← Finset.Ico_union_Ico_eq_Ico h1 (by omega : a + (n : ℤ) ≤ a + ((n + 1 : ℕ) : ℤ)),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ih h1]
    have : Finset.Ico (a + (n : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) = {a + (n : ℤ)} := by
      ext; simp; omega
    rw [this, Finset.sum_singleton]
    push_cast
    rw [show h * ((a : ℝ) + ((n : ℝ) + 1)) = h * ((a : ℝ) + n) + h by ring]
    exact intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)

/-- **Riemann sums of a continuous function.** -/
theorem abs_sum_sub_integral_le {F : ℝ → ℝ} (hFc : Continuous F) {h R ε C : ℝ} (hh : 0 < h)
    (hR : 0 ≤ R)
    (hF : ∀ y y', y ∈ Icc (-R) (R + h) → y' ∈ Icc (-R) (R + h) → |y - y'| ≤ h →
      |F y - F y'| ≤ ε) (hC : ∀ y ∈ Icc (-R) (R + h), |F y| ≤ C) :
    |∑ ℓ ∈ window h R, h * F (h * ℓ) - ∫ y in (-R)..R, F y| ≤ (2 * R + h) * ε + 2 * h * C := by
  set a := ⌈-R / h⌉
  set b := ⌈R / h⌉
  have ceil_bounds : ∀ x : ℝ, x * h ≤ h * ⌈x⌉ ∧ h * ⌈x⌉ < x * h + h := fun x => by
    have h1 := Int.le_ceil x
    have h2 := Int.ceil_lt_add_one x
    constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ceil_bounds (-R / h)
  obtain ⟨hb1, hb2⟩ := ceil_bounds (R / h)
  rw [div_mul_cancel₀ _ hh.ne'] at ha1 ha2 hb1 hb2
  have hab : a ≤ b := Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  have hcells := sum_cells_eq hFc h a b hab
  -- Cellwise errors.
  have hsum : |∑ ℓ ∈ window h R, h * F (h * ℓ) -
      ∑ ℓ ∈ window h R, ∫ y in (h * ℓ)..(h * ℓ + h), F y| ≤ (2 * R + h) * ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun ℓ hℓ => sum_sub_integral_le hFc hh hF ℓ hℓ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hF (-R) (-R) ⟨le_rfl, by linarith⟩
      ⟨le_rfl, by linarith⟩ (by simp [hh.le]))
    have hcard : ((window h R).card : ℝ) * h ≤ 2 * R + h := by
      rw [window, Int.card_Ico]
      have hc : (((⌈R / h⌉ - ⌈-R / h⌉).toNat : ℕ) : ℝ) = (b : ℝ) - a := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; rfl
      rw [hc]
      nlinarith
    nlinarith
  -- Boundary pieces.
  have hsplit : ∫ y in (h * a)..(h * b), F y = (∫ y in (h * a)..(-R), F y) +
      (∫ y in (-R)..R, F y) + ∫ y in R..(h * b), F y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  have hb1' : |∫ y in (h * a)..(-R), F y| ≤ C * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := h * a) (b := -R) (C := C)
      (f := F) fun y hy => by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_ge ha1] at hy
        exact hC y ⟨hy.1.le, by linarith [hy.2]⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (-R) ⟨le_rfl, by linarith⟩)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  have hb2' : |∫ y in R..(h * b), F y| ≤ C * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := R) (b := h * b) (C := C)
      (f := F) fun y hy => by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_le hb1] at hy
        exact hC y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (-R) ⟨le_rfl, by linarith⟩)
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hw : window h R = Finset.Ico a b := rfl
  rw [hw, hcells, hsplit] at hsum
  have := abs_le.1 hsum
  have h1 := abs_le.1 hb1'
  have h2 := abs_le.1 hb2'
  rw [hw, abs_le]
  constructor <;> linarith

end RiemannConv

end WantedExt.Biology.HamiltonJacobiLimitWanted
