/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinearProgrammingValueDifferentiability
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Convex.LinearProgrammingValueSensitivity

/-!
# Characterizing optimal dual vectors by the gradient

## Main results

`MathlibExtTest.Geometry.LinearProgrammingValueDifferentiability.optimal_dual_iff_eq_gradient`
derives both directions of the characterization: at an interior finite-domain point of
differentiability, a vector is optimal dual exactly when it equals the gradient's coordinates.
The reverse direction uses the existence conclusion of the imported theorem.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, §5.6.3, formula (5.58), in LP maximization form.
  https://web.stanford.edu/~boyd/cvxbook/
-/

public section

namespace MathlibExtTest.Geometry.LinearProgrammingValueDifferentiability

open scoped Matrix

open MathlibExt.Geometry.LinearProgrammingValueDifferentiability

/-- `MathlibExtTest.Geometry.LinearProgrammingValueDifferentiability.optimal_dual_iff_eq_gradient`
characterizes the optimal dual set as the singleton consisting of the gradient's coordinates
when the base point lies in the interior of the finite domain and the value is differentiable. -/
theorem optimal_dual_iff_eq_gradient {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (y : Fin m → ℝ) :
    let V (d : Fin m → ℝ) : EReal :=
      ⨆ x : {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    let v (d : EuclideanSpace ℝ (Fin m)) : ℝ := (V (WithLp.ofLp d)).toReal
    let OptimalDual (z : Fin m → ℝ) : Prop :=
      0 ≤ z ∧ c ≤ Aᵀ.mulVec z ∧
        ∀ w : Fin m → ℝ, 0 ≤ w → c ≤ Aᵀ.mulVec w → b ⬝ᵥ z ≤ b ⬝ᵥ w
    b ∈ interior {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} →
      DifferentiableAt ℝ v (WithLp.toLp 2 b) →
      (OptimalDual y ↔ y = WithLp.ofLp (gradient v (WithLp.toLp 2 b))) := by
  intro V v OptimalDual hfinite hdiff
  obtain ⟨hid, z, hz, _⟩ :=
    lp_optimal_dual_eq_gradient_and_unique A b c hfinite hdiff
  constructor
  · exact hid y
  · intro hy
    have hyz : y = z := hy.trans (hid z hz).symm
    exact hyz.symm ▸ hz

end MathlibExtTest.Geometry.LinearProgrammingValueDifferentiability
