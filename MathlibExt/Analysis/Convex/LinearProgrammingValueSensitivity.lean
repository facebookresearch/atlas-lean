/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# The supporting-price inequality for linear programs

For a finite real linear program in inequality form with nonnegative variables, suppose the
primal is feasible and bounded above at the base right-hand side. Every optimal dual vector there
gives an affine upper bound on the primal value at all perturbed right-hand sides, including
infeasible ones, where the value is $-\infty$.

## References

* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, §5.6.2, inequality (5.57), p. 250, specialized to minimizing $-c^{\mathsf T}x$
  over $x \ge 0$ with inequality right-hand side shifted by $b' - b$.
  https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf
-/

public section

namespace MathlibExt.Analysis.Convex.LPDuality

open scoped Matrix

/-- **Optimal dual solutions are supergradients of the LP value function.** For a real
$m \times n$ matrix $A$ and $c \in \mathbb{R}^n$, let $V(d)$ be the extended-real supremum of
$c^{\mathsf T}x$ over $x \ge 0$, $Ax \le d$, with $V(d) = -\infty$ when infeasible. Suppose
this primal problem is feasible and its objective is bounded above at $d = b$. If $y \ge 0$,
$A^{\mathsf T}y \ge c$, and $y$ minimizes $b^{\mathsf T}y$ over dual-feasible vectors, then
$V(b') \le V(b) + y^{\mathsf T}(b' - b)$ for every $b' \in \mathbb{R}^m$. Vector inequalities
are componentwise.

This is the LP maximization form of Boyd and Vandenberghe, *Convex Optimization*, §5.6.2,
inequality (5.57), p. 250. -/
theorem lp_value_le_add_optimal_dual_dot {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (y : Fin m → ℝ)
    (hfeas : ∃ x, 0 ≤ x ∧ A.mulVec x ≤ b)
    (hbdd : ∃ M : ℝ, ∀ x, 0 ≤ x → A.mulVec x ≤ b → c ⬝ᵥ x ≤ M)
    (hy : 0 ≤ y) (hyA : c ≤ Aᵀ.mulVec y)
    (hy_opt : ∀ z, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z) :
    let V (d : Fin m → ℝ) : EReal :=
      ⨆ x : {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    ∀ b', V b' ≤ V b + (↑(y ⬝ᵥ (b' - b)) : EReal) := by
  intro V b'
  obtain ⟨x, z, hx, hAx, hz, hzA, hgap⟩ := strong_linear_programming_duality A b c hfeas hbdd
  have hupper (d : Fin m → ℝ) : V d ≤ (↑(d ⬝ᵥ y) : EReal) :=
    iSup_le fun u => EReal.coe_le_coe_iff.mpr <|
      LPWeakDuality.weak_linear_programming_duality A d c u.property.1 u.property.2 hy hyA
  have hbase : V b = (↑(b ⬝ᵥ y) : EReal) := by
    refine le_antisymm (hupper b) ?_
    calc
      (↑(b ⬝ᵥ y) : EReal) ≤ ↑(b ⬝ᵥ z) := EReal.coe_le_coe_iff.mpr (hy_opt z hz hzA)
      _ = ↑(c ⬝ᵥ x) := congrArg Real.toEReal hgap.symm
      _ ≤ V b := le_iSup_of_le ⟨x, hx, hAx⟩ le_rfl
  calc
    V b' ≤ (↑(b' ⬝ᵥ y) : EReal) := hupper b'
    _ = V b + (↑(y ⬝ᵥ (b' - b)) : EReal) := by
      rw [hbase, ← EReal.coe_add, dotProduct_comm b y, ← dotProduct_add,
        add_sub_cancel, dotProduct_comm b' y]

end MathlibExt.Analysis.Convex.LPDuality
