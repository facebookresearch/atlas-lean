/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lyapunov's indirect method with existence of solutions

`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` bounds every
solution of `x' = f(x)` that is defined on all of `[0, ∞)` and starts near a zero `x⋆` of `f`
with Hurwitz Jacobian, but it does not produce solutions. When `f` is moreover `C¹` near `x⋆`,
`f` agrees near `x⋆` with a globally Lipschitz vector field, whose solutions exist for all times
(`MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`); the decay estimate keeps those
solutions inside the region where the two fields agree. This gives local exponential stability
of `x⋆` in the usual sense: every state near `x⋆` is the initial state of a forward solution,
and all forward solutions starting there decay to `x⋆` exponentially.

## Main results

* `exists_lipschitzWith_eqOn_closedBall`: a vector field that is `C¹` at `x⋆` agrees on a closed
  ball around `x⋆` with a globally Lipschitz vector field.
* `exists_solution_and_decay_of_contDiffAt`: local exponential stability with existence of
  solutions.
* `linear_globalSolution_decay`: for a Hurwitz matrix `A`, every forward solution of `x' = A x`
  decays exponentially, with constants independent of the solution.

## References

* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS (2012), Section 2.2.
-/

@[expose] public section

open Real Filter
open scoped Topology Matrix

namespace MathlibExt.Analysis.ODE.LinearizedStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **A `C¹` vector field is Lipschitz-extendable near a point.** Let `f : ℝ^ι → ℝ^ι` be `C¹` at
`x⋆` (sup norm on `ℝ^ι`). Then there are `ρ > 0`, `K ≥ 0` and a vector field `g` that is
`K`-Lipschitz on all of `ℝ^ι` and agrees with `f` on the closed ball of radius `ρ` about `x⋆`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS (2012),
Section 2.2 (a `C¹` field is locally Lipschitz); derived here from Mathlib's
`ContDiffAt.exists_lipschitzOnWith` and the McShane extension `LipschitzOnWith.extend_pi`. -/
theorem exists_lipschitzWith_eqOn_closedBall {f : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ}
    (hf : ContDiffAt ℝ 1 f xstar) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : NNReal, ∃ g : (ι → ℝ) → ι → ℝ,
      LipschitzWith K g ∧ Set.EqOn f g (Metric.closedBall xstar ρ) := by
  obtain ⟨K, U, hU, hLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hρ2 : 0 < ρ / 2 := by linarith
  have hsub : Metric.closedBall xstar (ρ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨g, hgLip, hgEq⟩ := (hLip.mono hsub).extend_pi
  exact ⟨ρ / 2, hρ2, K, g, hgLip, hgEq⟩

/-- **Lyapunov's indirect method with existence of solutions.** Let `f : ℝ^ι → ℝ^ι` (sup norm)
vanish at `x⋆`, be `C¹` at `x⋆`, and have Fréchet derivative at `x⋆` given by a Hurwitz matrix
`J` (every complex eigenvalue has negative real part). Then there are `δ, C, α > 0` such that
every state `x₀` with `‖x₀ - x⋆‖ < δ` is the initial state of a forward solution (a function
`x : ℝ → ℝ^ι` with `x 0 = x₀` and derivative `f (x t)` at every `t ≥ 0`), and every forward
solution with `x 0 = x₀` satisfies `‖x t - x⋆‖ ≤ C e^{-α t} ‖x₀ - x⋆‖` for all `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7
(asymptotic stability under a Hurwitz Jacobian, for `C¹` fields); derived here from
`globalSolution_decay_of_hasFDerivAt` and global existence for a Lipschitz extension of `f`
(`MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`). -/
theorem exists_solution_and_decay_of_contDiffAt {f : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ}
    {J : Matrix ι ι ℝ} (hfE : f xstar = 0)
    (hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) xstar)
    (hJ : J.IsHurwitz) (hC : ContDiffAt ℝ 1 f xstar) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : ι → ℝ, ‖x₀ - xstar‖ < δ →
      (∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
      ∀ x : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) → x 0 = x₀ →
        ∀ t, 0 ≤ t → ‖x t - xstar‖ ≤ C * exp (-(α * t)) * ‖x₀ - xstar‖ := by
  obtain ⟨ρ, hρ, K, g, hgLip, hgEq⟩ := exists_lipschitzWith_eqOn_closedBall hC
  have hgE : g xstar = 0 := by rw [← hgEq (Metric.mem_closedBall_self hρ.le), hfE]
  have hfg : f =ᶠ[𝓝 xstar] g := by
    filter_upwards [Metric.closedBall_mem_nhds xstar hρ] with z hz using hgEq hz
  have hgJ : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) xstar :=
    hfJ.congr_of_eventuallyEq hfg.symm
  obtain ⟨δ₁, C₁, α₁, hδ₁, hC₁, hα₁, hdec₁⟩ := globalSolution_decay_of_hasFDerivAt hgE hgJ hJ
  obtain ⟨δ₂, C₂, α₂, hδ₂, hC₂, hα₂, hdec₂⟩ := globalSolution_decay_of_hasFDerivAt hfE hfJ hJ
  refine ⟨min (min δ₁ δ₂) (ρ / (C₁ + 1)), C₂, α₂, by positivity, hC₂, hα₂,
    fun x₀ hx₀ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, -⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
        (fun _ => g) 0 x₀ K (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
    refine ⟨x, hx.1, fun t ht => ?_⟩
    have hlt1 : ‖x 0 - xstar‖ < δ₁ := by
      rw [hx.1]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdec := hdec₁ x (fun s _ => hx.2 s) hlt1 t ht
    have h3 : ‖x₀ - xstar‖ < ρ / (C₁ + 1) := hx₀.trans_le (min_le_right _ _)
    have hin : x t ∈ Metric.closedBall xstar ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hexp : exp (-(α₁ * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have h4 : (C₁ + 1) * ‖x₀ - xstar‖ ≤ ρ := by
        rw [lt_div_iff₀ (by linarith)] at h3
        linarith
      calc ‖x t - xstar‖ ≤ C₁ * exp (-(α₁ * t)) * ‖x 0 - xstar‖ := hdec
        _ ≤ C₁ * 1 * ‖x₀ - xstar‖ := by rw [hx.1]; gcongr
        _ ≤ ρ := by nlinarith [norm_nonneg (x₀ - xstar)]
    have := hx.2 t
    rwa [← hgEq hin] at this
  · intro x hx h0 t ht
    have hlt2 : ‖x 0 - xstar‖ < δ₂ := by
      rw [h0]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [h0] using hdec₂ x hx hlt2 t ht

/-- **Exponential stability of a Hurwitz linear system.** Let `A` be a real square matrix all of
whose complex eigenvalues have negative real part (`A.IsHurwitz`). Then there are `C, α > 0` such
that every function `x : ℝ → ℝ^ι` with derivative `A x(t)` at every `t ≥ 0` satisfies
`‖x t‖ ≤ C e^{-α t} ‖x 0‖` for all `t ≥ 0` (sup norm on `ℝ^ι`).

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3 (stability of
linear time-invariant systems `x' = A x` with `A` Hurwitz); derived here from
`globalSolution_decay_of_hasFDerivAt` for the linear field `x ↦ A x`, using that multiples of
solutions are solutions. -/
theorem linear_globalSolution_decay {A : Matrix ι ι ℝ} (hA : A.IsHurwitz) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (A *ᵥ x t) t) →
      ∀ t, 0 ≤ t → ‖x t‖ ≤ C * exp (-(α * t)) * ‖x 0‖ := by
  have hlin : (fun v : ι → ℝ => A *ᵥ v) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' A)) := by
    funext v
    simp [Matrix.toLin'_apply]
  have hd : HasFDerivAt (fun v : ι → ℝ => A *ᵥ v)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) 0 := by
    rw [hlin]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).hasFDerivAt
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ :=
    globalSolution_decay_of_hasFDerivAt (f := fun v => A *ᵥ v) (Matrix.mulVec_zero A) hd hA
  refine ⟨C, α, hC, hα, fun x hx t ht => ?_⟩
  set c : ℝ := δ / (2 * (‖x 0‖ + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hz : ∀ s, 0 ≤ s → HasDerivAt (fun u => c • x u) (A *ᵥ (c • x s)) s := fun s hs => by
    rw [Matrix.mulVec_smul]
    exact (hx s hs).const_smul c
  have hz0 : ‖c • x 0 - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hc.le, hcdef]
    have h1 : 0 ≤ ‖x 0‖ := norm_nonneg _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h := hdec (fun u => c • x u) hz hz0 t ht
  simp only [sub_zero, norm_smul, Real.norm_of_nonneg hc.le] at h
  have h2 : c * ‖x t‖ ≤ c * (C * exp (-(α * t)) * ‖x 0‖) := by linarith
  exact le_of_mul_le_mul_left h2 hc

end MathlibExt.Analysis.ODE.LinearizedStability
