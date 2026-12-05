/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersection

/-!
# The half-plane intersection bound

The theorem states correctness and the arithmetic, test and output bound together. It does not
supply a tree, give a bound on its size, or count bit complexity. A tree and its leaf labels are
chosen for the input length, before the coefficients of the half-planes are given.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Planar half-plane intersection in logarithmic work per constraint.** There is a uniform
constant such that, for each positive `n`, one algebraic computation tree computes the common
intersection of every list of `n` proper closed real half-planes. Its selected leaf supplies an
exact shape, including an empty or lower-dimensional intersection; a full-dimensional output
has at most `n` boundary edges. The reached vertices and output coordinate slots together cost
at most `C * n * (1 + ⌈log₂ n⌉)`. -/
theorem_wanted exists_halfPlaneIntersection_nlogn :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ∃ (program : AlgebraicComputationTree.Program (3 * n) 0)
        (labels : HalfPlaneOutput.Labels (3 * n) program),
        ∀ input : Vector ClosedHalfPlane n,
          ∃ (b : Bool) (steps slots : ℕ) (shape : HalfPlaneShape ℝ)
            (run : program.Evaluates (ClosedHalfPlane.coordinates input) Fin.elim0 b steps),
            HalfPlaneOutput.Returns (ClosedHalfPlane.coordinates input) run labels shape slots ∧
              shape.carrier = ClosedHalfPlane.common input ∧ shape.IsValid n ∧
              steps + slots ≤ C * n * (1 + Nat.clog 2 n)

end Cslib.Algorithms.Lean.Geometry
