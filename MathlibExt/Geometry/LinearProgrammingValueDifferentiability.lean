/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
import MathlibExt.Analysis.Convex.LinearProgrammingValueSensitivity

/-!
# Differentiability of the LP value function and shadow prices

## Main results

The theorem
`MathlibExt.Geometry.LinearProgrammingValueDifferentiability.lp_optimal_dual_eq_gradient_and_unique`
identifies every optimal dual vector with the gradient at an interior finite-domain point
where the real value function is differentiable, and proves existence and uniqueness.
The proof uses strong duality, the supporting-price inequality, and Fermat's theorem.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, §5.6.3, formula (5.58), in LP maximization form.
  https://web.stanford.edu/~boyd/cvxbook/
-/

public section

namespace MathlibExt.Geometry.LinearProgrammingValueDifferentiability

open scoped Matrix Topology

/-- **Differentiability of the LP value function and shadow prices.** Let `V(d)` be the
extended-real supremum of `cᵀx` over `x ≥ 0` and `Ax ≤ d`. If `b` is in the interior of
the set where `V` is finite and the real value function is differentiable at `b`, every
optimal dual vector equals its Euclidean gradient, and an optimal dual vector exists uniquely.
Dual feasibility means `y ≥ 0` and `Aᵀy ≥ c`; dual optimality minimizes `bᵀy`.

The finite-domain condition excludes both infinities before using `EReal.toReal`.
`WithLp.toLp 2` identifies coordinate vectors with Euclidean space, and `WithLp.ofLp`
returns the gradient's coordinates. The value is the same supremum as in
`MathlibExt.Analysis.Convex.LPDuality.lp_value_le_add_optimal_dual_dot`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.6.3, formula (5.58), in LP maximization form.
https://web.stanford.edu/~boyd/cvxbook/ -/
public theorem lp_optimal_dual_eq_gradient_and_unique {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    let V (d : Fin m → ℝ) : EReal :=
      ⨆ x : {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    let v (d : EuclideanSpace ℝ (Fin m)) : ℝ := (V (WithLp.ofLp d)).toReal
    let OptimalDual (y : Fin m → ℝ) : Prop :=
      0 ≤ y ∧ c ≤ Aᵀ.mulVec y ∧
        ∀ z : Fin m → ℝ, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z
    ∀ (hfinite : b ∈ interior {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤})
      (hdiff : DifferentiableAt ℝ v (WithLp.toLp 2 b)),
      (∀ y : Fin m → ℝ, OptimalDual y →
        y = WithLp.ofLp (gradient v (WithLp.toLp 2 b))) ∧
      ∃! y : Fin m → ℝ, OptimalDual y
    := by
  intro V v OptimalDual
  exact fun hfinite hdiff => by
    have hb : V b ≠ ⊥ ∧ V b ≠ ⊤ := interior_subset hfinite
    have hfeas : ∃ x, 0 ≤ x ∧ A.mulVec x ≤ b := by
      classical
      by_contra h
      have : IsEmpty {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ b} :=
        ⟨fun x => h ⟨x.val, x.property⟩⟩
      exact hb.1 (iSup_of_empty _)
    have hbdd : ∃ M : ℝ, ∀ x, 0 ≤ x → A.mulVec x ≤ b → c ⬝ᵥ x ≤ M := by
      refine ⟨(V b).toReal, fun x hx hAx => ?_⟩
      apply EReal.coe_le_coe_iff.mp
      exact (le_iSup_of_le ⟨x, hx, hAx⟩ le_rfl).trans (EReal.le_coe_toReal hb.2)
    have hid (y : Fin m → ℝ) (hy : OptimalDual y) :
        y = WithLp.ofLp (gradient v (WithLp.toLp 2 b)) := by
      have hs := MathlibExt.Analysis.Convex.LPDuality.lp_value_le_add_optimal_dual_dot
        A b c y hfeas hbdd hy.1 hy.2.1 hy.2.2
      have hn : ∀ᶠ d in 𝓝 (WithLp.toLp 2 b),
          V (WithLp.ofLp d) ≠ ⊥ ∧ V (WithLp.ofLp d) ≠ ⊤ :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).continuousAt.eventually
          (mem_interior_iff_mem_nhds.mp hfinite)
      have hsupport : ∀ᶠ d in 𝓝 (WithLp.toLp 2 b),
          v d ≤ v (WithLp.toLp 2 b) +
            inner ℝ (WithLp.toLp 2 y) (d - WithLp.toLp 2 b) := by
        filter_upwards [hn] with d hd
        have he : V (WithLp.ofLp d) ≤ V b + ↑(y ⬝ᵥ (WithLp.ofLp d - b)) :=
          hs (WithLp.ofLp d)
        rw [← EReal.coe_toReal hb.2 hb.1, ← EReal.coe_add] at he
        have hr := EReal.toReal_le_toReal he hd.1 (EReal.coe_ne_top _)
        simp only [EReal.toReal_coe] at hr
        have hi : inner ℝ (WithLp.toLp 2 y) (d - WithLp.toLp 2 b) =
            y ⬝ᵥ (WithLp.ofLp d - b) := by
          change inner ℝ (WithLp.toLp 2 y)
            (WithLp.toLp 2 (WithLp.ofLp d - b)) = _
          rw [EuclideanSpace.inner_toLp_toLp]
          simpa using dotProduct_comm (WithLp.ofLp d - b) y
        simpa only [hi] using hr
      let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y)
      have hmax : IsLocalMax (fun d => v d - L d) (WithLp.toLp 2 b) := by
        filter_upwards [hsupport] with d hd
        change v d - L d ≤ v (WithLp.toLp 2 b) - L (WithLp.toLp 2 b)
        have hle : v d ≤ v (WithLp.toLp 2 b) + L (d - WithLp.toLp 2 b) := hd
        rw [map_sub] at hle
        linarith
      have hz := hmax.hasFDerivAt_eq_zero (hdiff.hasFDerivAt.sub L.hasFDerivAt)
      have hg : WithLp.toLp 2 y = gradient v (WithLp.toLp 2 b) := by
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
        rw [toDual_gradient]
        exact (sub_eq_zero.mp hz).symm
      simpa using congrArg WithLp.ofLp hg
    constructor
    · exact hid
    · obtain ⟨x, y, hx, hAx, hy, hAy, hgap⟩ :=
        MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality
          A b c hfeas hbdd
      have hopt : OptimalDual y := by
        refine ⟨hy, hAy, fun z hz hAz => ?_⟩
        rw [← hgap]
        exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
          A b c hx hAx hz hAz
      exact ⟨y, hopt, fun z hz => (hid z hz).trans (hid y hopt).symm⟩

end MathlibExt.Geometry.LinearProgrammingValueDifferentiability
