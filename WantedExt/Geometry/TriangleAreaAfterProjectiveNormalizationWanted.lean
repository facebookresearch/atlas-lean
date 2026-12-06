/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.TwoD

@[expose] public section

namespace WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted

open EuclideanGeometry
open scoped EuclideanGeometry EuclideanSpace

/-- **Triangle area after projective normalization.** For homogeneous columns
`u_j = (x_j, y_j, w_j)` with positive weights, let `p_j = (x_j / w_j, y_j / w_j)`.
The unsigned triangle area is `|det M| / (2 * w₁ * w₂ * w₃)`, where `M` has columns
`u₁, u₂, u₃`. If every weight is at most `K` and `0 ≤ τ ≤ |det M|`, the area is at
least `τ / (2 * K^3)`. These conditions imply `K > 0`; degenerate triangles are allowed.

Source: Atlas, “Triangle area after projective normalization”, using
[`orientedTriangleArea_eq_det`](https://github.com/facebookresearch/atlas-lean/blob/d87e011873a4372df7f55abb975e29a11306ac29/MathlibExt/Geometry/TwoD.lean#L201-L222)
and Mathlib's
[`Matrix.det_updateCol_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L429-L432).
-/
public theorem_wanted triangleAreaAfterProjectiveNormalization
    (x1 y1 w1 x2 y2 w2 x3 y3 w3 : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    let p1 : ℝ² := WithLp.toLp 2 ![x1 / w1, y1 / w1]
    let p2 : ℝ² := WithLp.toLp 2 ![x2 / w2, y2 / w2]
    let p3 : ℝ² := WithLp.toLp 2 ![x3 / w3, y3 / w3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![x1, x2, x3; y1, y2, y3; w1, w2, w3]
    let A : ℝ := |orientedTriangleArea p1 p2 p3|
    A = |M.det| / (2 * w1 * w2 * w3) ∧
      ∀ (K τ : ℝ) (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hw3K : w3 ≤ K)
        (hτ0 : 0 ≤ τ) (hτdet : τ ≤ |M.det|), τ / (2 * K ^ 3) ≤ A

end WantedExt.Geometry.TriangleAreaAfterProjectiveNormalizationWanted
