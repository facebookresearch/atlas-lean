/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bretschneider's formula

The square of the sum of two triangle areas across a diagonal is expressed in terms of the
four side lengths and the sum of the angles opposite that diagonal.
-/

public section

namespace EuclideanGeometry

private theorem bretschneider_algebra (a b c d α γ : ℝ)
    (hcos : a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2 = 2 * (a * d * Real.cos α - b * c * Real.cos γ)) :
    let s := (a + b + c + d) / 2
    ((2 : ℝ)⁻¹ * a * d * Real.sin α + (2 : ℝ)⁻¹ * b * c * Real.sin γ) ^ 2 =
      (s - a) * (s - b) * (s - c) * (s - d) - a * b * c * d * Real.cos ((α + γ) / 2) ^ 2 := by
  intro s
  let x := a * d
  let y := b * c
  have htrig :
      (x * Real.sin α + y * Real.sin γ) ^ 2 + (x * Real.cos α - y * Real.cos γ) ^ 2 =
        (x + y) ^ 2 - 4 * x * y * Real.cos ((α + γ) / 2) ^ 2 := by
    have hhalf : Real.cos (α + γ) = 2 * Real.cos ((α + γ) / 2) ^ 2 - 1 := calc
      Real.cos (α + γ) = Real.cos (2 * ((α + γ) / 2)) := by
        rw [show 2 * ((α + γ) / 2) = α + γ by ring]
      _ = _ := Real.cos_two_mul _
    rw [Real.cos_add] at hhalf
    linear_combination x ^ 2 * Real.sin_sq_add_cos_sq α +
      y ^ 2 * Real.sin_sq_add_cos_sq γ - 2 * x * y * hhalf
  have hfactor : 4 * (x + y) ^ 2 - (a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2) ^ 2 =
      16 * (s - a) * (s - b) * (s - c) * (s - d) := by
    dsimp only [x, y, s]
    ring
  change a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2 = 2 * (x * Real.cos α - y * Real.cos γ) at hcos
  rw [hcos] at hfactor
  dsimp only [x, y] at htrig hfactor
  linear_combination (1 / 4 : ℝ) * htrig + (1 / 16 : ℝ) * hfactor

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Bretschneider's formula.** For points `A`, `B`, `C`, `D` with nondegenerate triangles
`ABD` and `CBD`, let $K$ be the sum of their areas, $a,b,c,d$ the successive side lengths of
$ABCD$, and $s = (a+b+c+d)/2$. If $\alpha$ and $\gamma$ are the angles at `A` and `C`, then

$$K^2 = (s-a)(s-b)(s-c)(s-d) - abcd\cos^2\!\left(\frac{\alpha+\gamma}{2}\right).$$

For a convex planar quadrilateral whose diagonals meet at a unique point interior to both,
these two triangles are nondegenerate and their areas sum to the area of the quadrilateral.
The identity for the sum itself does not require convexity or coplanarity.

The proof follows S. L. Loney, *Plane Trigonometry* (1893), Art. 221, pp. 251–252. -/
theorem bretschneider_formula (A B C D : P)
    (hABD : AffineIndependent ℝ ![B, A, D]) (hCBD : AffineIndependent ℝ ![B, C, D]) :
    let tABD : Affine.Triangle ℝ P := ⟨![B, A, D], hABD⟩
    let tCBD : Affine.Triangle ℝ P := ⟨![B, C, D], hCBD⟩
    let a := dist A B
    let b := dist B C
    let c := dist C D
    let d := dist D A
    let s := (a + b + c + d) / 2
    (tABD.volume + tCBD.volume) ^ 2 =
      (s - a) * (s - b) * (s - c) * (s - d) -
        a * b * c * d * Real.cos ((∠ B A D + ∠ B C D) / 2) ^ 2 := by
  intro tABD tCBD a b c d s
  have hvol₁ := tABD.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hvol₂ := tCBD.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  change tABD.volume = (2 : ℝ)⁻¹ * dist B A * dist A D * Real.sin (∠ B A D) at hvol₁
  change tCBD.volume = (2 : ℝ)⁻¹ * dist B C * dist C D * Real.sin (∠ B C D) at hvol₂
  rw [dist_comm B A, dist_comm A D] at hvol₁
  have hcos₁ := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B A D
  have hcos₂ := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
  rw [dist_comm B A] at hcos₁
  rw [dist_comm D C] at hcos₂
  have hcos : a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2 =
      2 * (a * d * Real.cos (∠ B A D) - b * c * Real.cos (∠ B C D)) := by
    dsimp only [a, b, c, d]
    linear_combination hcos₂ - hcos₁
  rw [hvol₁, hvol₂]
  exact bretschneider_algebra a b c d _ _ hcos

end EuclideanGeometry
