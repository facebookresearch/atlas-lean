/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norm division at two small positive radicands

## References

* [Willamette Math 356, *Quadratic Integers*](https://people.willamette.edu/~cstarr/math356/Notes/09-quadratic-integers.pdf), §3, pp. 4–5, final paragraph before §4; K. Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), §5, Examples 5.4, 5.7 and norm division, pp. 8–9.
-/

namespace Zsqrtd

private lemma error_sq (a n : ℤ) (hn : n ≠ 0) :
    4 * (a - n * round ((a : ℚ) / n))^2 ≤ n^2 := by
  let t := (a : ℚ) / n
  have H := abs_le.mp (abs_sub_round t)
  have H₂ := sq_le_sq' H.1 H.2
  have hc : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have he : (a : ℚ) - n * round t = n*(t-round t) := by dsimp [t]; field_simp
  have h : 4 * ((a : ℚ) - n * round t)^2 ≤ (n : ℚ)^2 := by
    rw [he, mul_pow]; nlinarith [mul_nonneg (sq_nonneg (n : ℚ)) (sub_nonneg.mpr H₂)]
  change 4*(a-n*round t)^2 ≤ n^2
  exact_mod_cast h

/-- **Norm-Euclidean real quadratic rings.** For $d=2,3$, divide any element $x$ of
$\mathbb Z[\sqrt d]$ by a nonzero $y$. There is a quotient $q$ with
$4|N(x-yq)|\le d|N(y)|$, so the absolute norm strictly decreases.

Source: [Willamette Math 356, *Quadratic
Integers*](https://people.willamette.edu/~cstarr/math356/Notes/09-quadratic-integers.pdf), §3, pp.
4–5, final paragraph before §4. The constant bound $4|N(r)|\le d|N(y)|$ is derived here from the
rounding proof. -/
public theorem real_quadratic_norm_division {d : ℤ} (hd : d = 2 ∨ d = 3) (x y : ℤ√d) (hy : y ≠ 0) :
    ∃ q, 4 * |(x - y*q).norm| ≤ d * |y.norm| ∧ |(x - y*q).norm| < |y.norm| := by
  have hns (n : ℤ) : d ≠ n*n := by
    rintro e
    have hdle : d ≤ 3 := by omega
    have h1 : -1 ≤ n := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ -n-2 by omega) (show 0 ≤ -n+2 by omega)]
    have h2 : n ≤ 1 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ n+2 by omega)]
    interval_cases n <;> omega
  have hn := (norm_eq_zero hns y).not.mpr hy
  let w := x * star y
  let q : ℤ√d := ⟨round ((w.re : ℚ)/y.norm), round ((w.im : ℚ)/y.norm)⟩
  let A := w.re-y.norm*q.re
  let B := w.im-y.norm*q.im
  have hk : y.norm*(x-y*q).norm = A^2 - d*B^2 := by
    dsimp only [A, B, w]
    simp only [norm_def, re_sub, im_sub, re_mul, im_mul, re_star, im_star]; ring
  have hA : 4*A^2 ≤ y.norm^2 := error_sq _ _ hn
  have hB : 4*B^2 ≤ y.norm^2 := error_sq _ _ hn
  have hN : 0 < |y.norm| := abs_pos.mpr hn
  have hle : 4*|(x-y*q).norm| ≤ d*|y.norm| := by
    apply le_of_mul_le_mul_right (a := |y.norm|) _ hN
    rw [mul_assoc, ← abs_mul, mul_comm (x-y*q).norm, hk, mul_assoc, ← sq, sq_abs]
    have HH : -(d * y.norm^2) ≤ 4*(A^2-d*B^2) ∧ 4*(A^2-d*B^2) ≤ d*y.norm^2 := by
      rcases hd with rfl | rfl <;> constructor <;> nlinarith [sq_nonneg A, sq_nonneg B]
    simpa [abs_mul] using abs_le.mpr HH
  exact ⟨q, hle, by rcases hd with rfl | rfl <;> linarith⟩

end Zsqrtd
