/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Uniqueness of solutions of the replicator equation

For a continuously differentiable fitness `f`, two solutions on `[0, ∞)` of the replicator equation
`x_i' = x_i (f_i(x) - f̄(x))` (`MathlibExt.Biology.Dynamics.Replicator.IsSolution f`) that agree at
time `0` agree at every time `t ≥ 0`. This applies to matrix games, whose fitness `y ↦ A y` is
linear (`contDiff_mulVec_fitness`).

## Main results

* `eq_of_initial`: for a continuously differentiable fitness `f`, two solutions of the replicator
  equation of `f` on `[0, ∞)` with the same initial state agree at every `t ≥ 0`.

## Implementation notes

For a continuously differentiable `f`, the replicator field `y ↦ (y_i (f_i(y) - f̄(y)))_i` is
continuously differentiable too, hence locally Lipschitz, and a solution is an integral curve of it
on `[0, ∞)`, so the forward uniqueness of `MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn`
applies.
-/

@[expose] public section

open Set Matrix

namespace Domains.Biology.Dynamics.Replicator

open MathlibExt.Biology.Dynamics.Replicator

variable {ι : Type*} [Fintype ι]

-- For every matrix `A`, the fitness `y ↦ A y` of the matrix game is smooth.
theorem contDiff_mulVec_fitness (A : Matrix ι ι ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : ι → ℝ => A *ᵥ z := by
  refine contDiff_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- **Uniqueness of replicator solutions.** Let the fitness `f` be continuously differentiable.
If `x` and `y` solve the replicator equation `x_i' = x_i (f_i(x) - f̄(x))` on `[0, ∞)` and
`x 0 = y 0`, then `x t = y t` for every `t ≥ 0`.

Source: derived here, from the forward uniqueness of solutions of an autonomous equation with a
locally Lipschitz field (`MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn`). -/
theorem eq_of_initial {f : (ι → ℝ) → ι → ℝ} {x y : ℝ → ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hx : IsSolution f x) (hy : IsSolution f y) (h0 : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = y t := by
  have hF : ContDiff ℝ 1 fun (z : ι → ℝ) (i : ι) => z i * (f z i - meanFitness f z) := by
    have hfi : ∀ j, ContDiff ℝ 1 fun z : ι → ℝ => f z j := fun j => contDiff_pi.1 hf j
    have hap : ∀ j, ContDiff ℝ 1 fun z : ι → ℝ => z j := fun j => contDiff_apply ℝ (fun _ => ℝ) j
    refine contDiff_pi.2 fun i => ?_
    simp only [meanFitness]
    exact (hap i).mul ((hfi i).sub (ContDiff.sum fun j _ => (hap j).mul (hfi j)))
  have hcurve : ∀ {u : ℝ → ι → ℝ}, IsSolution f u →
      IsIntegralCurveOn u (fun _ (z : ι → ℝ) (i : ι) => z i * (f z i - meanFitness f z))
        (Ici 0) :=
    fun hu s hs => (hasDerivAt_pi.2 fun i => hu.hasDerivAt i s hs).hasDerivWithinAt
  exact MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn hF.locallyLipschitz (hcurve hx)
    (hcurve hy) h0 ht

end Domains.Biology.Dynamics.Replicator
