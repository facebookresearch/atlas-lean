/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linearizations of vector fields on `ℝ × ℝ`

Two facts about a vector field `F : ℝ × ℝ → ℝ × ℝ` (sup norm) linearized at a zero:

* a linear map `(u, v) ↦ (a u, k u + b v)` of `ℝ × ℝ` has eigenvalues exactly `a` and `b`
  (`hasEigenvalue_iff_of_apply`);
* Lyapunov's indirect method: if `F (z₀) = 0` and `F` has at `z₀` the derivative
  `(u, v) ↦ (a u + b v, c u + d v)` with `!![a, b; c, d]` Hurwitz, then `z₀` is locally
  exponentially stable (`isLocallyExponentiallyStable_of_hasFDerivAt`).

## Implementation notes

The second fact is
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`, stated for
`Fin 2 → ℝ`, carried to `ℝ × ℝ` along `ContinuousLinearEquiv.finTwoArrow`, which preserves the sup
norms. Local exponential stability is relative to forward solutions on
`[0, ∞)` (`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`).
-/

@[expose] public section

open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)

namespace MathlibExt.Analysis.ODE.PlanarLinearization

/-- **Eigenvalues of a lower-triangular linear map of `ℝ × ℝ`.** If
`L (u, v) = (a u, k u + b v)` for all `u, v`, then the eigenvalues of `L` are exactly `a` and `b`.

Source: derived here; S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32 (the
eigenvalues of a triangular matrix are its diagonal entries). -/
theorem hasEigenvalue_iff_of_apply {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {a k b : ℝ}
    (hL : ∀ u v, L (u, v) = (a * u, k * u + b * v)) (μ : ℝ) :
    Module.End.HasEigenvalue (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ ↔ μ = a ∨ μ = b := by
  have hvec : ∀ w : ℝ × ℝ, w ≠ 0 → L w = μ • w → Module.End.HasEigenvalue
      (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) μ := fun w hw h =>
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h, hw⟩)
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hw⟩ := h.exists_hasEigenvector
    have h1 := Module.End.mem_eigenspace_iff.1 (Module.End.hasEigenvector_iff.1 hw).1
    have h0 := (Module.End.hasEigenvector_iff.1 hw).2
    rw [ContinuousLinearMap.coe_coe, hL, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
      smul_eq_mul] at h1
    by_cases hu : u = 0
    · subst hu
      have hv : v ≠ 0 := fun hv => h0 (by rw [hv]; rfl)
      right
      exact (mul_right_cancel₀ hv (by linarith [h1.2])).symm
    · left
      exact (mul_right_cancel₀ hu h1.1).symm
  · rintro (h | h)
    · by_cases hab : a = b
      · refine hvec (0, 1) (by simp) ?_
        rw [hL, h, hab]
        ext <;> simp
      · refine hvec (a - b, k) (fun h0 => hab (sub_eq_zero.1 (congrArg Prod.fst h0))) ?_
        rw [hL, h]
        refine Prod.ext (by simp) ?_
        simp only [Prod.smul_mk, smul_eq_mul]
        ring
    · refine hvec (0, 1) (by simp) ?_
      rw [hL, h]
      ext <;> simp

-- The map `(Fin 2 → ℝ) → ℝ × ℝ`, `v ↦ (v 0, v 1)`, preserves the sup norms.
private theorem norm_finTwoArrow_symm (w : ℝ × ℝ) :
    ‖(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm w‖ = ‖w‖ := by
  rw [ContinuousLinearEquiv.finTwoArrow_symm_apply, Prod.norm_def]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i <;> simp
  · exact max_le (by simpa using norm_le_pi_norm ![w.1, w.2] 0)
      (by simpa using norm_le_pi_norm ![w.1, w.2] 1)

/-- **Lyapunov's indirect method on `ℝ × ℝ`.** Let `F : ℝ × ℝ → ℝ × ℝ` vanish at `z₀` and have at
`z₀` the derivative `L`, with `L (u, v) = (a u + b v, c u + d v)` for all `u, v`. If the matrix
`!![a, b; c, d]` is Hurwitz (every complex eigenvalue has negative real part), then `z₀` is locally
exponentially stable for `z' = F(z)`: there are `r, C, α > 0` such that every forward solution
with `‖z(0) - z₀‖ < r` satisfies `‖z(t) - z₀‖ ≤ C e^{-α t} ‖z(0) - z₀‖` for all `t ≥ 0` (sup norm).
Only differentiability of `F` at `z₀` is assumed, and the conclusion concerns the forward solutions
that exist; it does not assert that there are any.

The source's version: for `F` continuously differentiable near `z₀` with a Hurwitz Jacobian at
`z₀`, the equilibrium `z₀` is asymptotically stable (H. K. Khalil, *Nonlinear Systems*, 3rd ed.,
Prentice Hall (2002), §4.3, Theorem 4.7).

Source: derived here from
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` on `Fin 2 → ℝ`. -/
theorem isLocallyExponentiallyStable_of_hasFDerivAt {F : ℝ × ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {a b c d : ℝ} (hF : F z₀ = 0) (hL : HasFDerivAt F L z₀)
    (hLapp : ∀ u v, L (u, v) = (a * u + b * v, c * u + d * v))
    (hH : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz) :
    IsLocallyExponentiallyStable F z₀ := by
  set e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w => e.symm (F (e w)) with hGdef
  have hG0 : G (e.symm z₀) = 0 := by simp [hGdef, hF]
  have hGL : HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; c, d]))
      (e.symm z₀) := by
    have hL' : HasFDerivAt F L (e (e.symm z₀)) := by rwa [e.apply_symm_apply]
    have h1 := hL'.comp (e.symm z₀) e.hasFDerivAt
    have h2 := (e.symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ).hasFDerivAt.comp (e.symm z₀) h1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => funext fun i => ?_)
    fin_cases i <;> simp [e, hLapp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hG0 hGL hH
  refine ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => ?_⟩
  have hn : ∀ s, ‖e.symm (x s) - e.symm z₀‖ = ‖x s - z₀‖ := fun s => by
    rw [← map_sub, norm_finTwoArrow_symm]
  have hxG : ∀ s, 0 ≤ s → HasDerivAt (fun s => e.symm (x s)) (G (e.symm (x s))) s := by
    intro s hs
    have := (e.symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ).hasFDerivAt.comp_hasDerivAt s (hx s hs)
    have hGx : G (e.symm (x s)) = e.symm (F (x s)) := by simp [hGdef]
    rw [hGx]
    exact this
  have := hdec (fun s => e.symm (x s)) hxG (by rw [hn]; exact hx0) t ht
  rwa [hn, hn] at this

end MathlibExt.Analysis.ODE.PlanarLinearization
