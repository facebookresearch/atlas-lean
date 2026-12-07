/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Euclidean.HadwigerFinsler

public section

namespace MetaMathlibExt

/-- **Weitzenböck's inequality.** For a nondegenerate triangle in the real Euclidean plane,
write `a`, `b`, `c` for the side lengths and `Δ` for its area. Then
`4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2`, with equality if and only if `a = b ∧ b = c`.
The binder `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` encodes affine independence.

Source: D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe,
*Note on Hadwiger–Finsler's inequalities*, Journal of Mathematical Inequalities 6 (2012),
no. 1, 57–64, §2.1 and inequality (1), https://files.ele-math.com/articles/jmi-06-05.pdf.
See also Wikipedia, *Weitzenböck's inequality*, revision 1363842456, and
*Hadwiger–Finsler inequality*, revision 1373522519, related inequalities. -/
theorem_wanted weitzenbock_inequality
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let Δ := t.volume
    (4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2) ∧
      (4 * Real.sqrt 3 * Δ = a ^ 2 + b ^ 2 + c ^ 2 ↔ a = b ∧ b = c)

end MetaMathlibExt
