/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rational point of infinite order on the congruent-number curve for five

After the first doubling, the $2$-adic absolute value of the $x$-coordinate exceeds $1$.
We use the duplication formula to show that it then increases on each doubling.

## References

* Keith Conrad, [*The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf),
  Example 4.4 and Table 2, pp. 6–7 (the point), and Remark 4.10, p. 12 (infinite order).
* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. II, Remark 5.2(c), p. 65 (testing multiples by duplication).
-/

namespace WeierstrassCurve.Affine

open IsAbsoluteValue

local notation "E" => (⟨0, 0, 0, -25, 0⟩ : Affine ℚ)

/-- **A point on the congruent-number curve for five.** The rational point $(-4,6)$ on
$y^2=x^3-25x$ (Conrad, *The congruent number problem*, Example 4.4, Table 2). -/
@[expose] public def congruentNumberFivePoint : Point E := .some (-4) 6 (by
  norm_num [nonsingular_iff, equation_iff])

/-- **Doubling the point for five.** On $y^2=x^3-25x$ over $\mathbb Q$, the double of
$(-4,6)$ is $(1681/144,-62279/1728)$. Computed here from the point in Conrad,
*The congruent number problem*, Example 4.4, Table 2. -/
public theorem two_nsmul_congruentNumberFivePoint :
    2 • congruentNumberFivePoint = .some (1681 / 144) (-62279 / 1728) (by
      norm_num [nonsingular_iff, equation_iff]) := by
  rw [two_nsmul, congruentNumberFivePoint, Point.add_self_of_Y_ne (by norm_num [negY])]
  congr 1 <;> norm_num [addY, negAddY, negY, addX, slope]

private noncomputable def normX (P : Point E) : ℚ := padicNorm 2 (P.xRep 0)

private lemma norm_two : padicNorm 2 2 = 1 / 2 := by
  simpa using padicNorm.padicNorm_p (p := 2) (by decide)

private lemma normX_double_point : normX (2 • congruentNumberFivePoint) = 16 := by
  rw [two_nsmul_congruentNumberFivePoint]
  change padicNorm 2 (1681 / 144) = 16
  have h₁ : padicNorm 2 1681 = 1 := (padicNorm.nat_eq_one_iff (p := 2) 1681).2 (by decide)
  have h₂ : padicNorm 2 9 = 1 := (padicNorm.nat_eq_one_iff (p := 2) 9).2 (by decide)
  rw [show (144 : ℚ) = 2 ^ 4 * 9 by norm_num, padicNorm.div, padicNorm.mul,
    abv_pow (padicNorm 2), norm_two, h₁, h₂]
  norm_num

-- The duplication formula in factored form for this curve.
private lemma double_x {x y : ℚ} (h : Nonsingular E x y) (hy : y ≠ negY E x y) :
    ((Point.some x y h + Point.some x y h).xRep 0) =
      (x ^ 2 + 25) ^ 2 / ((2 ^ 2 * x) * (x ^ 2 - 25)) := by
  rw [Point.xRep_add_self_of_Y_ne h hy]
  change (_ / _ : ℚ) = _
  congr 1 <;> norm_num [b₂, b₄, b₆, b₈] <;> ring

-- Outside the 2-adic unit ball the numerator and denominator of the duplication formula
-- have norms |x|⁴ and |x|³/4, respectively.
private lemma normX_double {P : Point E} (hP : 1 < normX P) :
    normX (P + P) = 4 * normX P := by
  cases P with
  | zero => simp [normX, Point.xRep] at hP
  | some x y h =>
    change 1 < padicNorm 2 x at hP
    have hx : x ≠ 0 := by rintro rfl; norm_num at hP
    have hsq : 1 < padicNorm 2 (x ^ 2) := by rw [abv_pow (padicNorm 2)]; nlinarith
    have h25 : padicNorm 2 25 = 1 := (padicNorm.nat_eq_one_iff (p := 2) 25).2 (by decide)
    have hplus : padicNorm 2 (x ^ 2 + 25) = padicNorm 2 x ^ 2 := by
      rw [padicNorm.add_eq_max_of_ne (by linarith), max_eq_left (by linarith),
        abv_pow (padicNorm 2)]
    have hminus : padicNorm 2 (x ^ 2 - 25) = padicNorm 2 x ^ 2 := by
      have hneg : padicNorm 2 (-25) = 1 := (padicNorm.neg 25).trans h25
      rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne (by linarith), max_eq_left (by linarith),
        abv_pow (padicNorm 2)]
    have hy : y ≠ negY E x y := by
      simp only [negY, zero_mul, sub_zero]
      intro he
      have hy : y = 0 := by linarith
      have heq := (equation_iff ..).mp h.1
      have hz : x * (x ^ 2 - 25) = 0 := by
        simp [hy] at heq
        linarith [heq]
      rw [(mul_eq_zero.mp hz).resolve_left hx, padicNorm.zero] at hminus
      nlinarith
    change padicNorm 2 ((Point.some x y h + Point.some x y h).xRep 0) = 4 * padicNorm 2 x
    rw [double_x h hy, padicNorm.div, abv_pow (padicNorm 2), padicNorm.mul, padicNorm.mul,
      abv_pow (padicNorm 2), norm_two, hplus, hminus]
    field_simp
    ring

/-- **Infinite order on the congruent-number curve for five.** The point $(-4,6)$ has
infinite order in the rational point group of $y^2=x^3-25x$ (Conrad, *The congruent number
problem*, Example 4.4, Table 2, and Remark 4.10). -/
public theorem not_isOfFinAddOrder_congruentNumberFivePoint :
    ¬ IsOfFinAddOrder congruentNumberFivePoint := by
  classical
  intro h
  let S := AddSubmonoid.multiples congruentNumberFivePoint
  have hS : (S : Set (Point E)).Finite := h.finite_multiples
  have h₂ : 2 • congruentNumberFivePoint ∈ S := ⟨2, rfl⟩
  obtain ⟨P, hP, hmax⟩ := hS.toFinset.exists_max_image normX ⟨_, hS.mem_toFinset.mpr h₂⟩
  have hlarge := hmax _ (hS.mem_toFinset.mpr h₂)
  rw [normX_double_point] at hlarge
  have hdouble := hmax (P + P) (hS.mem_toFinset.mpr <| S.add_mem (hS.mem_toFinset.mp hP)
    (hS.mem_toFinset.mp hP))
  rw [normX_double (by linarith)] at hdouble
  linarith

end WeierstrassCurve.Affine
