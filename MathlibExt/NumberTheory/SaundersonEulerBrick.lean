/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saunderson's family of Euler bricks

An Euler brick requires three integral face diagonals, not an integral space diagonal. The
formulas below work for every positive integer Pythagorean triple; no primitiveness assumption
is needed. A zero in one of the two signed edge formulas would give a rational square root
of three, so taking absolute values gives positive, not merely nonnegative, edges.

## References

* O. Knill, *A research problem: Euler bricks*, Math 21a, Fall 2006, p. 1.
  <https://abel.math.harvard.edu/archive/21a_fall_06/handouts/oliver/ice_distance_eulermirror.pdf>
* D. Himane, *Primitive Euler brick generator*, Corollary 3, (17)–(18), pp. 6–7, and Table 6,
  [arXiv:2405.13061v1](https://arxiv.org/abs/2405.13061v1).
-/

namespace MathlibExt.NumberTheory

/-- **Euler brick with specified diagonals.** The positive integers $a,b,c$ are the edge lengths
of a cuboid whose three positive face diagonals have lengths $d,e,f$, on faces with sides
$(a,b)$, $(a,c)$ and $(b,c)$ respectively.

Source: O. Knill, *A research problem: Euler bricks*, Math 21a, Fall 2006, p. 1, definition,
<https://abel.math.harvard.edu/archive/21a_fall_06/handouts/oliver/ice_distance_eulermirror.pdf>. -/
@[expose] public def IsEulerBrickWith (a b c d e f : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    PythagoreanTriple a b d ∧ PythagoreanTriple a c e ∧ PythagoreanTriple b c f

private lemma three_mul_sq_ne_sq (u v : ℤ) (hv : 0 < v) : u ^ 2 ≠ 3 * v ^ 2 := by
  intro h
  have hs : IsSquare ((3 : ℕ) : ℚ) := by
    refine ⟨(u : ℚ) / v, ?_⟩
    change (3 : ℚ) = _
    field_simp; exact_mod_cast h.symm
  exact (by decide +kernel : ¬ IsSquare (3 : ℕ)) (Rat.isSquare_natCast_iff.mp hs)

/-- **Saunderson's Euler bricks.** For positive integers $u,v,w$ with $u^2+v^2=w^2$, the edges
$|u(4v^2-w^2)|$, $|v(4u^2-w^2)|$, $4uvw$ have the respective face diagonals
$w^3$, $u(4v^2+w^2)$, $v(4u^2+w^2)$.

Source: D. Himane, *Primitive Euler brick generator*, Corollary 3, (17)–(18), pp. 6–7,
[arXiv:2405.13061v1](https://arxiv.org/abs/2405.13061v1), for primitive input;
O. Knill gives the family for Pythagorean input in *A research problem: Euler bricks*, p. 1,
<https://abel.math.harvard.edu/archive/21a_fall_06/handouts/oliver/ice_distance_eulermirror.pdf>. -/
public theorem saunderson_euler_brick {u v w : ℤ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : PythagoreanTriple u v w) :
    IsEulerBrickWith |u * (4 * v ^ 2 - w ^ 2)| |v * (4 * u ^ 2 - w ^ 2)| (4 * u * v * w)
      (w ^ 3) (u * (4 * v ^ 2 + w ^ 2)) (v * (4 * u ^ 2 + w ^ 2)) := by
  have he : w ^ 2 = u ^ 2 + v ^ 2 := by simpa only [pow_two] using h.eq.symm
  have hn₁ : 4 * v ^ 2 - w ^ 2 ≠ 0 := fun hz ↦ three_mul_sq_ne_sq u v hv (by linarith)
  have hn₂ : 4 * u ^ 2 - w ^ 2 ≠ 0 := fun hz ↦ three_mul_sq_ne_sq v u hu (by linarith)
  refine ⟨abs_pos.mpr (mul_ne_zero hu.ne' hn₁), abs_pos.mpr (mul_ne_zero hv.ne' hn₂),
    by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · unfold PythagoreanTriple
    rw [← sq, ← sq, ← sq, sq_abs, sq_abs, show (w ^ 3) ^ 2 = (w ^ 2) ^ 3 by ring, he]; ring
  · unfold PythagoreanTriple
    rw [← sq, sq_abs]; ring
  · unfold PythagoreanTriple
    rw [← sq, sq_abs]; ring

/-- **The Euler brick with edges 44, 117, 240.** The respective face diagonals are 125, 244,
and 267.

Source: D. Himane, *Primitive Euler brick generator*, Table 6, first row, p. 7,
[arXiv:2405.13061v1](https://arxiv.org/abs/2405.13061v1); the first two edges have been
interchanged. -/
public theorem euler_brick_44_117_240 : IsEulerBrickWith 44 117 240 125 244 267 := by
  unfold IsEulerBrickWith PythagoreanTriple
  decide

end MathlibExt.NumberTheory
