/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Hadwiger–Finsler inequality

For a nondegenerate triangle in a real Euclidean affine space, the Hadwiger–Finsler lower bound
on the sum of the squares of the side lengths is sharp exactly for equilateral triangles.
There is no restriction on the dimension of the ambient space.

## References

* P. Finsler and H. Hadwiger, *Einige Relationen im Dreieck*, Commentarii Mathematici
  Helvetici 10 (1937), 316–326, doi:10.1007/BF01214300, the source of the inequality.
* D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe, *Note on Hadwiger–Finsler's
  inequalities*, Journal of Mathematical Inequalities 6 (2012), no. 1, 57–64,
  the lower bound in (1), its proof in §3, and Remark 2 (p. 61).
-/

public section

namespace MetaMathlibExt

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **Hadwiger–Finsler inequality.** For a nondegenerate triangle in any real Euclidean affine
space, write `a`, `b`, `c` for the side lengths, `Δ` for the intrinsic area, and `Q` for
$(a-b)^2+(b-c)^2+(c-a)^2$. Then $Q+4\sqrt{3}\,\Delta \le a^2+b^2+c^2$, or equivalently
$4\sqrt{3}\,\Delta \le 2(ab+bc+ca)-(a^2+b^2+c^2)$. Equality holds in the first inequality
exactly when $a=b=c$.

The inequality is due to Finsler and Hadwiger (1937). The proof follows §3 of Marinescu, Monea,
Opincariu and Stroe, where it is the lower bound in (1), with equality as in their Remark 2. -/
theorem hadwiger_finsler_inequality (t : Affine.Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let Δ := t.volume
    let Q := (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2
    (Q + 4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2) ∧
      (4 * Real.sqrt 3 * Δ ≤ 2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2)) ∧
      (Q + 4 * Real.sqrt 3 * Δ = a ^ 2 + b ^ 2 + c ^ 2 ↔ a = b ∧ b = c) := by
  intro a b c Δ Q
  let s := (a + b + c) / 2
  let x := s - a
  let y := s - b
  let z := s - c
  have habc : a = y + z ∧ b = z + x ∧ c = x + y := by
    dsimp [x, y, z, s]
    constructor
    · ring
    · constructor <;> ring
  have hx : 0 ≤ x := by
    have h : a ≤ b + c := by
      simpa only [a, b, c, dist_comm (t.points 2) (t.points 0),
        dist_comm (t.points 2) (t.points 1)] using
          dist_triangle (t.points 2) (t.points 0) (t.points 1)
    dsimp [x, s]
    linarith
  have hy : 0 ≤ y := by
    have h : b ≤ a + c := by
      simpa only [a, b, c, dist_comm (t.points 2) (t.points 1),
        dist_comm (t.points 1) (t.points 0)] using
          dist_triangle (t.points 2) (t.points 1) (t.points 0)
    dsimp [y, s]
    linarith
  have hz : 0 ≤ z := by
    have h : c ≤ a + b := by
      simpa only [a, b, c, dist_comm (t.points 0) (t.points 2),
        dist_comm (t.points 2) (t.points 1), add_comm] using
          dist_triangle (t.points 0) (t.points 2) (t.points 1)
    dsimp [z, s]
    linarith
  have hHeron : Δ ^ 2 = s * x * y * z := by
    simpa only [Δ, s, x, y, z, a, b, c, dist_comm (t.points 1) (t.points 0),
      dist_comm (t.points 2) (t.points 1), mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc] using
        t.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 2) (i₂ := 1) (i₃ := 0)
          (by decide) (by decide) (by decide)
  have hΔ : 0 < Δ := t.volume_pos
  have hx' : 0 < x := hx.lt_of_ne (by
    intro h
    rw [← h, mul_zero, zero_mul, zero_mul] at hHeron
    exact (pow_pos hΔ 2).ne' hHeron)
  have hz' : 0 < z := hz.lt_of_ne (by
    intro h
    rw [← h, mul_zero] at hHeron
    exact (pow_pos hΔ 2).ne' hHeron)
  let k := x * y + y * z + z * x
  let d := Real.sqrt 3 * Δ
  have hk : 0 ≤ k :=
    add_nonneg (add_nonneg (mul_nonneg hx hy) (mul_nonneg hy hz)) (mul_nonneg hz hx)
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) hΔ.le
  have hs : s = x + y + z := by dsimp [x, y, z, s]; ring
  have hgap :
      2 * (k ^ 2 - d ^ 2) = (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by
    dsimp only [k, d]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hHeron, hs]
    ring
  have hxy := sq_nonneg (x * y - y * z)
  have hyz := sq_nonneg (y * z - z * x)
  have hzx := sq_nonneg (z * x - x * y)
  have hdk : d ≤ k := (sq_le_sq₀ hd hk).mp (by linarith only [hgap, hxy, hyz, hzx])
  have hside : a ^ 2 + b ^ 2 + c ^ 2 - Q = 4 * k := by
    dsimp only [Q, k]
    rw [habc.1, habc.2.1, habc.2.2]
    ring
  have halt : 2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2) = 4 * k := by
    dsimp only [Q] at hside
    linear_combination hside
  have harea : 4 * Real.sqrt 3 * Δ = 4 * d := by dsimp [d]; ring
  rw [harea, halt]
  refine ⟨by linarith, by linarith, ?_⟩
  constructor
  · intro heq
    have hkd : k = d := by linarith
    rw [hkd, sub_self, mul_zero] at hgap
    have h₁ : y * z = z * x := by nlinarith only [hgap, hxy, hyz, hzx]
    have h₂ : z * x = x * y := by nlinarith only [hgap, hxy, hyz, hzx]
    have hyx : y = x := mul_right_cancel₀ hz'.ne' (by simpa only [mul_comm z x] using h₁)
    have hzy : z = y := mul_right_cancel₀ hx'.ne' (by simpa only [mul_comm x y] using h₂)
    exact ⟨by linarith [habc.1, habc.2.1], by linarith [habc.2.1, habc.2.2]⟩
  · rintro ⟨hab, hbc⟩
    have hyx : y = x := by linarith [habc.1, habc.2.1]
    have hzy : z = y := by linarith [habc.2.1, habc.2.2]
    rw [hzy, hyx] at hgap
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hgap
    have heq : d = k := (sq_eq_sq₀ hd hk).mp (by linarith)
    linarith

end MetaMathlibExt
