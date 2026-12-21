/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Reading the height of a broken line in its parameter plane
-/

public noncomputable section
open Set AffineMap
namespace Topology.ComplexAlgebraicDetours

/-- **Peak of the track at height $t$.** The complex number $1/2+it$. -/
@[expose]
def peak (t : ℝ) : ℂ := ⟨1 / 2, t⟩

/-- **Two-leg track in the parameter plane.** The union of the real segments from $0$ and from
$1$ to `peak t` $=1/2+it$. -/
@[expose]
def track (t : ℝ) : Set ℂ := segment ℝ 0 (peak t) ∪ segment ℝ 1 (peak t)

private lemma leg_coords (b t s : ℝ) :
    (lineMap (b : ℂ) (peak t) s).re = b + s * (1 / 2 - b) ∧
      (lineMap (b : ℂ) (peak t) s).im = s * t := by
  simp [lineMap_apply_module', peak, add_comm]

lemma on_leg {b : ℝ} (hb : 1 / 2 - b ≠ 0) {w : ℂ} (hw : w ≠ (b : ℂ)) (t : ℝ) :
    w ∈ segment ℝ (b : ℂ) (peak t) ↔
      let s := (w.re - b) / (1 / 2 - b)
      0 < s ∧ s ≤ 1 ∧ t = w.im / s := by
  let s := (w.re - b) / (1 / 2 - b)
  change _ ↔ 0 < s ∧ s ≤ 1 ∧ t = w.im / s
  rw [segment_eq_image_lineMap]; constructor
  · rintro ⟨u, hu, eu⟩
    have ur := (leg_coords b t u).1; have ui := (leg_coords b t u).2
    rw [eu] at ur ui
    have us : s = u := (div_eq_iff hb).mpr (by linarith)
    have un : u ≠ 0 := by rintro rfl; exact hw (by simpa using eu.symm)
    rw [us]; exact ⟨lt_of_le_of_ne hu.1 un.symm, hu.2, (eq_div_iff un).mpr (by linarith)⟩
  · rintro ⟨hs, h1, ht⟩; refine ⟨s, ⟨hs.le, h1⟩, Complex.ext ?_ ?_⟩
    · rw [(leg_coords b t s).1]; have e : s * (1 / 2 - b) = w.re - b := div_mul_cancel₀ _ hb
      linarith
    · rw [(leg_coords b t s).2]; have e := (eq_div_iff hs.ne').mp ht; linarith

/-- **A complex obstacle other than the endpoints excludes at most one midpoint height.**
Take the real segments from $0$ and $1$ to $1/2+it$ in the complex plane. A point other than
$0,1$ lies on their union only if its real part is strictly between $0$ and $1$. In that strip
the unique obstructed height is its imaginary part divided by twice the smaller of its real
part and one minus its real part.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem hit_iff {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (t : ℝ) : w ∈ track t ↔
    0 < w.re ∧ w.re < 1 ∧ t = w.im / (2 * min w.re (1 - w.re)) := by
  change _ ∨ _ ↔ _
  have l := on_leg (b := 0) (by norm_num) (w := w) (by simpa using h0) t
  have r := on_leg (b := 1) (by norm_num) (w := w) (by simpa using h1) t
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at l r; rw [l, r]
  rw [show (w.re - 0) / (1 / 2 - 0) = 2 * w.re by ring,
    show (w.re - 1) / (1 / 2 - 1) = 2 * (1 - w.re) by ring]
  by_cases e : w.re ≤ 1 / 2
  · rw [min_eq_left (by linarith)]; constructor
    · rintro (⟨h, _, eq⟩ | ⟨h, k, eq⟩)
      · exact ⟨by linarith, by linarith, eq⟩
      · have mid : 1 - w.re = w.re := by linarith
        rw [mid] at eq; exact ⟨by linarith, by linarith, eq⟩
    · rintro ⟨h, _, eq⟩; exact Or.inl ⟨by linarith, by linarith, eq⟩
  · rw [min_eq_right (by linarith)]; constructor
    · rintro (⟨_, k, _⟩ | ⟨h, _, eq⟩)
      · linarith
      · exact ⟨by linarith, by linarith, eq⟩
    · rintro ⟨_, h, eq⟩; exact Or.inr ⟨by linarith, by linarith, eq⟩

end Topology.ComplexAlgebraicDetours
