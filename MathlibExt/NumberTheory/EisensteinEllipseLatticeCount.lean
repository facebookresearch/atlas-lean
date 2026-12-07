/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.LatticePointCubeSandwich

/-!
# Counting lattice points in the Eisenstein ellipse

Completing the square sends the ellipse to a disc by a linear map of determinant
`√3 / 2`. The unit-cube sandwich compares the count with the areas of two ellipses
whose transformed radii differ from `√n` by at most three.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Corollary 45.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
* The two unit-cube inclusions, cardinality comparisons, and small-radius case split
  adapt the Gauss-circle proof `gauss_circle_asymptotic` in
  `MathlibExt/Geometry/LatticePointAsymptotics.lean`.
-/

open MeasureTheory LatticePointCubeSandwich

namespace MetaMathlibExt

/-- **Lattice points in the ellipse $x^2 + xy + y^2 \le n$, asymptotically.** There is a real
constant $C$ such that for every integer $n \ge 1$, the number $E(n)$ of pairs
$(x, y) \in \mathbb{Z}^2$ with $x^2 + xy + y^2 \le n$ satisfies
$\bigl| E(n) - \tfrac{2}{3}\sqrt{3}\,\pi n \bigr| \le C\sqrt{n}$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 45 (`jis-2024-24.2.5-cor-45`). -/
public theorem card_eisenstein_ellipse_asymptotic :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ n} : ℝ) -
          2 / 3 * Real.sqrt 3 * Real.pi * n| ≤ C * Real.sqrt n := by
  let A : ℝ := 2 / 3 * Real.sqrt 3 * Real.pi
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨15 * A, fun n hn => ?_⟩
  let r := Real.sqrt (n : ℝ)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn₀
  let s := Real.sqrt 3 / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 3 / 4 := by
    rw [show s = Real.sqrt 3 / 2 from rfl, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs.le zero_le_one).mp (by norm_num [hs_sq])
  have hs_inv : s⁻¹ = (2 / 3 : ℝ) * Real.sqrt 3 := by
    have hroot : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
    dsimp only [s]
    field_simp [hroot] <;> nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, s]
  let e := Complex.measurableEquivPi
  let z (y : Fin 2 → ℝ) : ℂ := e.symm (M.toLin' y)
  let D (t : ℝ) : Set (Fin 2 → ℝ) := M.toLin' ⁻¹' (e.symm ⁻¹' Metric.closedBall (0 : ℂ) t)
  let corner (v : Fin 2 → ℤ) (i : Fin 2) : ℝ := (v i : ℝ)
  let Z : Set (Fin 2 → ℤ) := {v | corner v ∈ D r}
  have mem_ellipse (y : Fin 2 → ℝ) (t : ℝ) : y ∈ D t ↔ ‖z y‖ ≤ t := by
    simp only [D, z, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have re_coord (y : Fin 2 → ℝ) : (z y).re = y 0 + (1 / 2) * y 1 := by
    simp [z, e, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have im_coord (y : Fin 2 → ℝ) : (z y).im = s * y 1 := by
    simp [z, e, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have norm_sq (y : Fin 2 → ℝ) : ‖z y‖ ^ 2 = y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_coord, im_coord]
    linear_combination y 1 ^ 2 * hs_sq
  have ellipse_bounded (t : ℝ) : Bornology.IsBounded (D t) := by
    let T := max t 0
    have hT : 0 ≤ T := le_max_right t 0
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * T, fun y hy => ?_⟩
    have hle : ‖z y‖ ≤ T := ((mem_ellipse y t).mp hy).trans (le_max_left t 0)
    have hsq := (sq_le_sq₀ (norm_nonneg _) hT).mpr hle
    rw [norm_sq] at hsq
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hT)).mpr
      (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hT), sq_abs]
      nlinarith only [hsq, sq_nonneg (y 0 + y 1), sq_nonneg (y 1), sq_nonneg T]
    · rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hT), sq_abs]
      nlinarith only [hsq, sq_nonneg (y 0 + y 1), sq_nonneg (y 0), sq_nonneg T]
  have ellipse_area (t : ℝ) (ht : 0 ≤ t) : (volume (D t)).toReal = A * t ^ 2 := by
    have hdet : LinearMap.det M.toLin' = s := by
      simp [M, LinearMap.det_toLin', Matrix.det_fin_two_of]
    have hdet₀ : LinearMap.det M.toLin' ≠ 0 := by
      rw [hdet]
      exact hs.ne'
    change (volume (M.toLin' ⁻¹' (e.symm ⁻¹' Metric.closedBall (0 : ℂ) t))).toReal = _
    rw [Measure.addHaar_preimage_linearMap _ hdet₀, hdet,
      Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv, Complex.volume_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht, ENNReal.coe_toReal]
    change |s⁻¹| * (t ^ 2 * Real.pi) = A * t ^ 2
    rw [abs_of_pos (inv_pos.mpr hs), hs_inv]
    dsimp only [A]
    ring
  have cube_dist (v : Fin 2 → ℤ) (y : Fin 2 → ℝ) (hy : y ∈ integerUnitCube v) :
      ‖z y - z (corner v)‖ ≤ 3 := by
    have hcoord (i : Fin 2) : 0 ≤ y i - corner v i ∧ y i - corner v i ≤ 1 := by
      obtain ⟨hlo, hhi⟩ := mem_integerUnitCube_iff.mp hy i
      change corner v i ≤ y i at hlo
      change y i < corner v i + 1 at hhi
      constructor <;> linarith
    have hre : |(z y - z (corner v)).re| ≤ 3 / 2 := by
      rw [Complex.sub_re, re_coord, re_coord, abs_le]
      have h0 := hcoord 0
      have h1 := hcoord 1
      constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]
    have him : |(z y - z (corner v)).im| ≤ 1 := by
      rw [Complex.sub_im, im_coord, im_coord, ← mul_sub, abs_mul,
        abs_of_pos hs, abs_of_nonneg (hcoord 1).1]
      exact (mul_le_mul_of_nonneg_left (hcoord 1).2 hs.le).trans (by simpa only [mul_one] using hs₁)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hre, him])
  have card_eq : Nat.card Z =
      Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ n} := by
    refine Nat.card_congr ((finTwoArrowEquiv ℤ).subtypeEquiv fun v => ?_)
    change corner v ∈ D r ↔ (v 0 : ℤ) ^ 2 + v 0 * v 1 + (v 1 : ℤ) ^ 2 ≤ (n : ℤ)
    rw [mem_ellipse, ← sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hr), norm_sq, hr_sq]
    change ((v 0 : ℤ) : ℝ) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + (v 1 : ℝ) ^ 2 ≤ (n : ℝ) ↔ _
    exact_mod_cast (Iff.rfl :
      ((v 0 : ℤ) ^ 2 + v 0 * v 1 + (v 1 : ℤ) ^ 2 ≤ (n : ℤ)) ↔ _)
  -- Compare the same integer corners with the inner and outer cube sets at scale one.
  have hsub : Z ⊆ innerCubeSet (D (r + 3)) 1 := by
    intro v hv
    rw [mem_innerCubeSet_iff]
    intro y hy
    simp only [div_one]
    apply (mem_ellipse _ _).mpr
    exact (norm_le_norm_add_norm_sub' (z y) (z (corner v))).trans
      (add_le_add ((mem_ellipse _ _).mp hv) (cube_dist v y hy))
  have hfinite : (innerCubeSet (D (r + 3)) 1).Finite :=
    (finite_outerCubeSet _ (ellipse_bounded (r + 3)) zero_lt_one).subset
      (innerCubeSet_subset_outerCubeSet _ _)
  have upper : (Nat.card Z : ℝ) ≤ A * (r + 3) ^ 2 := by
    have hle := Set.ncard_le_ncard hsub hfinite
    simp only [← Nat.card_coe_set_eq] at hle
    calc
      _ ≤ (Nat.card (innerCubeSet (D (r + 3)) 1) : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by
        simpa only [one_pow, mul_one, ellipse_area (r + 3) (by linarith : 0 ≤ r + 3)] using
          (cube_measure_sandwich _ (ellipse_bounded (r + 3)) zero_lt_one).1
  have lower (h : 3 ≤ r) : A * (r - 3) ^ 2 ≤ (Nat.card Z : ℝ) := by
    have hin : outerCubeSet (D (r - 3)) 1 ⊆ Z := by
      intro v hv
      obtain ⟨y, hy, hyD⟩ := mem_outerCubeSet_iff.mp hv
      simp only [div_one] at hyD
      apply (mem_ellipse _ _).mpr
      have hle := (norm_le_norm_add_norm_sub (z y) (z (corner v))).trans
        (add_le_add ((mem_ellipse _ _).mp hyD) (cube_dist v y hy))
      linarith only [hle]
    have hle := Set.ncard_le_ncard hin (hfinite.subset hsub)
    simp only [← Nat.card_coe_set_eq] at hle
    calc
      _ ≤ (Nat.card (outerCubeSet (D (r - 3)) 1) : ℝ) := by
        simpa only [one_pow, mul_one, ellipse_area (r - 3) (sub_nonneg.mpr h)] using
          (cube_measure_sandwich _ (ellipse_bounded (r - 3)) zero_lt_one).2
      _ ≤ _ := by exact_mod_cast hle
  change |((Nat.card _ : ℕ) : ℝ) - A * (n : ℝ)| ≤ (15 * A) * r
  rw [← card_eq, ← hr_sq, abs_le]
  constructor
  · by_cases h : 3 ≤ r
    · have hpoly : r ^ 2 - 15 * r ≤ (r - 3) ^ 2 := by nlinarith only [hr]
      have hscaled := mul_le_mul_of_nonneg_left hpoly hA
      nlinarith only [hscaled, lower h]
    · have hpoly : r ^ 2 ≤ 15 * r := by
        have hm := mul_le_mul_of_nonneg_right (show r ≤ 15 by linarith only [h])
          (zero_le_one.trans hr)
        simpa only [pow_two] using hm
      have hscaled := mul_le_mul_of_nonneg_left hpoly hA
      nlinarith only [hscaled, Nat.cast_nonneg (α := ℝ) (Nat.card Z)]
  · have hpoly : (r + 3) ^ 2 ≤ r ^ 2 + 15 * r := by nlinarith only [hr]
    have hscaled := mul_le_mul_of_nonneg_left hpoly hA
    nlinarith only [hscaled, upper]

end MetaMathlibExt
