/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Chemostat
public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exponential attraction to chemostat washout above the critical dilution rate
-/

@[expose] public section

namespace WantedExt.Biology.ChemostatWashoutStabilityWanted

open Matrix
open Domains.Biology.Dynamics.Chemostat (vectorField)
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

/-- **Exponential attraction to chemostat washout above the critical dilution rate.**
For positive Monod parameters `μm, Ks`, dilution rate `D`, feed substrate concentration `Sf`
and yield `y`, the balances are `X' = (μ(S) - D) X` and
`S' = D (Sf - S) - μ(S) X / y`, where `μ(S) = μm S / (Ks + S)`.
At washout `w = (0, Sf)`, the Jacobian is `[[Dc - D, 0], [-Dc / y, -D]]`,
where `Dc = μ(Sf)`, with complex eigenvalues exactly `Dc - D` and `-D`.
If `Dc < D`, its trace is negative, its determinant is `-D * (Dc - D) > 0`, and it is Hurwitz.
There are uniform `δ, C, α > 0` such that every forward-global solution starting within
distance `δ` of washout satisfies the stated exponential estimate for all `t ≥ 0`.
States have biomass, substrate order and the maximum norm on `Fin 2 → ℝ`.
Solution existence is assumed, not concluded. At `D = Dc`, zero is an eigenvalue and the
Hurwitz criterion fails. The Monod denominator is positive near washout since `Ks + Sf > 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd ed., paperback, seventh printing (November 2026), Nob Hill Publishing, §10.5,
Eq. (10.18), p. 596, washout stability, p. 597, and Exercise 10.7, p. 615;
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/.
The negative lower-left entry follows by differentiating Eq. (10.18), correcting the
opposite sign in Exercise 10.7. The decay principle is
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`;
washout and the threshold are given by
`Domains.Biology.Dynamics.Chemostat.equilibria_and_washout_threshold`.
The proposition follows the existing formalization
`Domains.Biology.Dynamics.Chemostat.washout_linearization_and_exponential_decay`. -/
theorem_wanted washout_linearization_and_exponential_decay {μm Ks D Sf y : ℝ}
    (hμm : 0 < μm) (hKs : 0 < Ks) (hD : 0 < D) (hSf : 0 < Sf) (hy : 0 < y) :
    let Dc := mmRate μm Ks Sf
    let F := vectorField (mmRate μm Ks) D Sf y
    let w : Fin 2 → ℝ := ![0, Sf]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![Dc - D, 0; -Dc / y, -D]
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
      (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = ↑(Dc - D) ∨ z = ↑(-D)) ∧
      (Dc < D → J.trace < 0 ∧ J.det = -D * (Dc - D) ∧ 0 < J.det ∧ J.IsHurwitz ∧
        ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 2 → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) → ‖x 0 - w‖ < δ →
            ∀ t, 0 ≤ t → ‖x t - w‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - w‖) ∧
      (D = Dc → (0 : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧ ¬ J.IsHurwitz)

end WantedExt.Biology.ChemostatWashoutStabilityWanted
