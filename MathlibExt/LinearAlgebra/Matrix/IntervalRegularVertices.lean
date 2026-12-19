/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rohn's signed-vertex determinant criterion

A singular member yields a null vector with a fixed column sign pattern. Each row of a
matrix with that same null vector can then be interpolated between two signed endpoint rows.
Multilinearity extends a common strict determinant sign from those endpoints to that matrix.
-/

public section

open Finset Set

namespace Matrix
namespace IntervalVertices

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

private def line (A D : Mat n) (t : Fin n → ℝ) : Mat n := of fun i j ↦ A i j - t i * D i j

private lemma interpolate (A D : Mat n) (s : ℝ)
    (vertices : ∀ y, (∀ i, |y i| = 1) → 0 < s * (line A D y).det)
    (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) : 0 < s * (line A D t).det := by
  classical
  suffices claim : ∀ u : Finset (Fin n), ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) →
      (∀ i ∉ u, |v i| = 1) → 0 < s * (line A D v).det from claim univ t ht (by simp)
  intro u; induction u using Finset.induction_on with
  | empty => intro v _ h; exact vertices v (by simpa using h)
  | @insert i u hi ih =>
    intro v hv fixed
    let row (r : ℝ) : Fin n → ℝ := fun j ↦ A i j - r * D i j
    let M := line A D v
    have corner (r : ℝ) (hr : |r| = 1) : 0 < s * (M.updateRow i (row r)).det := by
      have eq : M.updateRow i (row r) = line A D (Function.update v i r) := by
        ext a b; by_cases h : a = i
        · subst a; simp [line, row]
        · simp [M, line, h]
      rw [eq]; apply ih
      · intro a; by_cases e : a = i <;> simp [Function.update, e, hr, hv]
      · intro a ha; by_cases e : a = i
        · subst a; simpa using hr
        · rw [Function.update_of_ne e]; exact fixed a (by simp [ha, e])
    let w := (1 + v i) / 2
    have wi := abs_le.mp (hv i)
    have hw : 0 ≤ w ∧ w ≤ 1 := by dsimp [w]; constructor <;> linarith
    have split : M.updateRow i (w • row 1 + (1 - w) • row (-1)) = M := by
      ext a b; by_cases e : a = i
      · subst a; simp [row, w, M, line]; ring
      · rw [updateRow_ne e]
    change 0 < s * M.det
    rw [← congrArg det split, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
    have p := corner 1 (by norm_num); have q := corner (-1) (by norm_num)
    by_cases hz : w = 0
    · simpa [hz] using q
    · nlinarith only [mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hz)) p,
        mul_nonneg (sub_nonneg.mpr hw.2) q.le]

private lemma sign_fixed (A Δ : Mat n) (hΔ : ∀ i j, 0 ≤ Δ i j)
    (reg : ∀ B : Mat n, (∀ i j, |B i j - A i j| ≤ Δ i j) → B.det ≠ 0) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ B : Mat n, (∀ i j, |B i j - A i j| ≤ Δ i j) → 0 < s * B.det := by
  have ha := reg A (by simpa using hΔ)
  let s : ℝ := if 0 < A.det then 1 else -1
  have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have start : 0 < s * A.det := by
    by_cases h : 0 < A.det
    · simp [s, h]
    · simpa [s, h] using (lt_of_le_of_ne (le_of_not_gt h) ha)
  refine ⟨s, hs, ?_⟩; intro B hB
  let f (r : ℝ) := s * (A + r • (B - A)).det
  have cont : Continuous f := by dsimp [f]; fun_prop
  have fzero : f 0 = s * A.det := by simp [f]
  have fone : f 1 = s * B.det := by simp [f]
  by_contra! endpt
  obtain ⟨r, hr, root⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
    cont.continuousOn (show 0 ∈ Icc (f 1) (f 0) by
      simpa [fone, fzero] using And.intro endpt start.le)
  have inside (i j) : |(A + r • (B - A)) i j - A i j| ≤ Δ i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      add_sub_cancel_left, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)).trans (by simpa using hB i j)
  have sn : s ≠ 0 := by intro h; simp [h] at hs
  exact (mul_ne_zero sn (reg _ inside)) root

private lemma null_line {A B Δ : Mat n}
    (hB : ∀ i j, |B i j - A i j| ≤ Δ i j) {x : Fin n → ℝ} (hx : B *ᵥ x = 0) :
    ∃ (z t : Fin n → ℝ), (∀ j, |z j| = 1) ∧ (∀ i, |t i| ≤ 1) ∧
      line A (Δ * diagonal z) t *ᵥ x = 0 := by
  classical
  let z (j : Fin n) : ℝ := if 0 ≤ x j then 1 else -1
  have hz (j) : |z j| = 1 := by dsimp [z]; split_ifs <;> norm_num
  have zx (j) : z j * x j = |x j| := by
    dsimp [z]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge]
  let d (i : Fin n) := ∑ j, Δ i j * |x j|
  have bd (i) : |(A *ᵥ x) i| ≤ d i := by
    have eq : (A *ᵥ x) i = ∑ j, (A i j - B i j) * x j := by
      simp_rw [sub_mul]; rw [sum_sub_distrib]; change _ = _ - (B *ᵥ x) i
      rw [hx]; simp [mulVec, dotProduct]
    rw [eq]; apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro j _
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg _)
  let t (i : Fin n) := (A *ᵥ x) i / d i
  have frac (i) : |t i| ≤ 1 ∧ t i * d i = (A *ᵥ x) i := by
    by_cases h : d i = 0
    · have hr := abs_nonpos_iff.mp (h ▸ bd i); simp [t, h, hr]
    · have hp := lt_of_le_of_ne ((abs_nonneg _).trans (bd i)) (Ne.symm h)
      exact ⟨by simpa [t, abs_div, abs_of_pos hp, div_le_iff₀ hp] using bd i, div_mul_cancel₀ _ h⟩
  refine ⟨z, t, hz, fun i ↦ (frac i).1, ?_⟩; funext i
  change (∑ j, (A i j - t i * (Δ * diagonal z) i j) * x j) = 0
  simp_rw [mul_diagonal, sub_mul, mul_assoc, zx]; rw [sum_sub_distrib, ← mul_sum]
  exact sub_eq_zero.mpr (frac i).2.symm

end IntervalVertices

open IntervalVertices in
/-- **Rohn's signed-vertex criterion for regularity of an interval matrix.**
For a square real midpoint matrix $A$ and entrywise nonnegative radii $\Delta$, every matrix
$B$ with $|B-A|\le\Delta$ is nonsingular if and only if the determinants of
$A-\operatorname{diag}(y)\Delta\operatorname{diag}(z)$ have a common strict sign as $y,z$
range independently over all sign vectors. Merely testing for nonzero determinants is weaker.

Source: J. Rohn, *Forty Necessary and Sufficient Conditions for Regularity of Interval
Matrices: A Survey*, Electronic Journal of Linear Algebra 18 (2009), 500–512,
doi:10.13001/1081-3810.1327; §3, (3.1)–(3.2), p. 501; Theorem 4.1, (xxxii), p. 505
(https://www.cs.cas.cz/~rohn/publist/regconds.pdf). Rohn credits his earlier Theorem 5.1(C1)
in *Systems of linear interval equations* (1989), as recorded in Figure 5.1, p. 507.
The empty-matrix case is included here. -/
theorem interval_regular_iff_signed_vertex_det {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℝ)
    (hΔ : ∀ i j, 0 ≤ Δ i j) :
    (∀ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |B i j - A i j| ≤ Δ i j) → B.det ≠ 0) ↔
      ∃ s : ℝ, |s| = 1 ∧ ∀ y z : Fin n → ℝ, (∀ i, |y i| = 1) → (∀ i, |z i| = 1) →
        0 < s * (A - diagonal y * Δ * diagonal z).det := by
  classical
  have eq (y z : Fin n → ℝ) : A - diagonal y * Δ * diagonal z = line A (Δ * diagonal z) y := by
    ext i j; simp [line, Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_assoc]
  constructor
  · intro all; obtain ⟨s, hs, every⟩ := sign_fixed A Δ hΔ all
    refine ⟨s, hs, fun y z hy hz ↦ every _ ?_⟩; intro i j
    simp [Matrix.sub_apply, mul_diagonal, diagonal_mul, abs_mul, hy, hz, abs_of_nonneg (hΔ i j)]
  · rintro ⟨s, _, all⟩ B hB singular
    obtain ⟨x, xn, hx⟩ := B.exists_mulVec_eq_zero_iff.mpr singular
    obtain ⟨z, t, hz, ht, same⟩ := null_line hB hx
    have p := interpolate A (Δ * diagonal z) s (fun y hy ↦ (eq y z) ▸ all y z hy hz) t ht
    have zero := (line A (Δ * diagonal z) t).exists_mulVec_eq_zero_iff.mp ⟨x, xn, same⟩
    simp [zero] at p

end Matrix
