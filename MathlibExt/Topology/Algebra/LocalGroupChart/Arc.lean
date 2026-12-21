/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Circle
import Mathlib.Tactic

/-!
# The standard circle arc and its inverse coordinate
-/

public noncomputable section
open Set Metric Function Topology
open scoped Real
namespace Topology.LocalGroupChart

/-- **`phase` at zero.** `phase T 0 = 1`. -/
lemma phase_zero (T : ℝ) : phase T 0 = 1 := by rw [phase_read]; simp

/-- **The centered quotient chart has the usual open arc as image and scaled argument as inverse.**
For a positive period $T$ and $0<r\le T/2$, the phase image of $(-r,r)$ is the standard
centered open arc of angular radius $2\pi r/T$. Its inverse sends a point $z$ of that image
to $T\arg(z)/(2\pi)$, with the principal argument measured in radians.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154; it uses Mathlib's centered arc and principal argument. -/
theorem centered_read {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (hi : r + r ≤ T) :
    let e := circle_chart hT hr hr hi
    phase T '' Ioo (-r) r = Circle.centeredArc ((2 * π / T) * r) ∧
      ∀ z : phase T '' Ioo (-r) r, (e.symm z).val = T * (z.val : ℂ).arg / (2 * π) := by
  intro e; let k := 2 * π / T; have hk : 0 < k := by dsimp [k]; positivity
  have kr : k * r ≤ π := by
    dsimp [k]; rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  constructor
  · ext z; change (∃ x ∈ Ioo (-r) r, phase T x = z) ↔ ∃ y ∈ {y : ℝ | |y| < k * r}, Circle.exp y = z
    constructor
    · rintro ⟨x, hx, rfl⟩; refine ⟨k * x, ?_, (phase_read ..).symm⟩
      change |k * x| < k * r; rw [abs_mul, abs_of_pos hk]
      exact mul_lt_mul_of_pos_left (abs_lt.mpr hx) hk
    · rintro ⟨y, hy, rfl⟩; change |y| < k * r at hy
      have xy : |y / k| < r := by
        rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk]
        simpa [mul_comm] using hy
      refine ⟨y / k, abs_lt.mp xy, ?_⟩; rw [phase_read]
      change Circle.exp (k * (y / k)) = _; congr 1; field_simp
  · intro z; let x := e.symm z
    have read : phase T x.val = z.val :=
      (circle_read hT hr hr hi x).symm.trans (congrArg Subtype.val (e.apply_symm_apply z))
    have bound : |k * x.val| < π := by
      rw [abs_mul, abs_of_pos hk]
      exact (mul_lt_mul_of_pos_left (abs_lt.mpr x.property) hk).trans_le kr
    rw [← read, phase_read]
    change x.val = T * ((Circle.exp (k * x.val) : Circle) : ℂ).arg / (2 * π)
    rw [Circle.arg_exp (abs_lt.mp bound).1 (abs_lt.mp bound).2.le]; dsimp [k]; field_simp

/-- **A real-to-circle chart preserves products forward and fails the inverse law.**
The half-turn window $(-1/2,1/2)$ and its phase image are open neighborhoods of the identities
in the additive real line and multiplicative unit circle. The phase homeomorphism preserves all
sums formed inside its source, but its inverse does not preserve all products formed inside
its target.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154 (definition p. 153). The particular window is derived here. -/
theorem circle_example :
    let W := Ioo (-(1 / 2 : ℝ)) (1 / 2)
    let V := phase 1 '' W
    IsOpen W ∧ (0 : ℝ) ∈ W ∧ IsOpen V ∧ (1 : Circle) ∈ V ∧
      ∃ e : W ≃ₜ V, (∀ x : W, (e x).val = Circle.exp (2 * π * x.val)) ∧
        preserves (· + ·) (· * ·) e ∧ ¬ preserves (· * ·) (· + ·) e.symm := by
  intro W V; have h : (0 : ℝ) < 1 / 2 := by norm_num
  have width : (1 / 2 : ℝ) + 1 / 2 ≤ 1 := by norm_num
  have hz : (0 : ℝ) ∈ W := by constructor <;> norm_num
  have law := circle_laws zero_lt_one h h width
  refine ⟨isOpen_Ioo, hz, open_phase zero_lt_one W isOpen_Ioo, ⟨0, hz, phase_zero 1⟩,
    circle_chart zero_lt_one h h width, ?_, law.1, fun inv => ?_⟩
  · intro x; simpa [phase_read] using circle_read zero_lt_one h h width x
  · have k := (law.2.mp inv).1; norm_num at k

end Topology.LocalGroupChart
