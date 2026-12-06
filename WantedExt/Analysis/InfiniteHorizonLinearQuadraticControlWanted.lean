/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.LinearControllability
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal Matrix

@[expose] public section

namespace MathlibExt.Analysis.Control.InfiniteHorizonLinearQuadraticControlWanted

/-- A locally integrable control and its Carathéodory trajectory on nonnegative time. -/
def IsAdmissibleTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrableOn ω (Ici 0) volume ∧ ContinuousOn ξ (Ici 0) ∧ ξ 0 = x ∧
    ∀ t ∈ Ici 0, ξ t = x + ∫ s in (0 : ℝ)..t,
      A.toEuclideanLin (ξ s) + B.toEuclideanLin (ω s)

/-- The nonnegative infinite-horizon cost, allowing the value infinity. -/
noncomputable def infiniteHorizonCost {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin m)) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
    (inner ℝ (ω t) (R.toEuclideanLin (ω t)) + inner ℝ (ξ t) (Q.toEuclideanLin (ξ t)))

/-- **Infinite-horizon linear-quadratic control and the algebraic Riccati equation.**
For a controllable real system `ẋ = A x + B u`, symmetric positive-definite `R` and symmetric
positive-semidefinite `Q`, the Riccati solution starting at zero is nondecreasing in the
positive-semidefinite order and converges to a symmetric positive-semidefinite solution `Π`
of the algebraic Riccati equation. For every initial state `x`, the minimum infinite-horizon
cost is `xᵀ Π x`, attained by constant feedback `F = -R⁻¹ Bᵀ Π`; every minimizing control agrees
with this closed-loop control almost everywhere on nonnegative time. If `Q` is positive
definite, then `Π` is positive definite and every closed-loop solution tends to zero.

Controls are locally integrable and trajectories satisfy the integral equation, so changes
on null sets are allowed. The cost is an extended nonnegative Lebesgue integral. Matrix
positivity includes symmetry over `ℝ`. Controllability on `[0, 1]` is equivalent to the Kalman
rank condition by `isControllableOn_iff_kalman` and hence to controllability on any positive
horizon. The given Riccati solution is defined on `[0, ∞)`, with a right derivative at zero.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Section 8.4, equations (8.53)–(8.55), Lemma 8.4.1 (pp. 380–382),
and Theorem 41 (p. 384),
http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf. -/
theorem_wanted infinite_horizon_linear_quadratic_control {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hcontrollable : IsControllableOn A.toEuclideanLin.toContinuousLinearMap
      B.toEuclideanLin.toContinuousLinearMap 1)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (hP₀ : P 0 = 0)
    (hP : ∀ t ∈ Ici 0, HasDerivWithinAt P
      (-P t * B * R⁻¹ * Bᵀ * P t + P t * A + Aᵀ * P t + Q) (Ici 0) t) :
    (∀ s ∈ Ici 0, ∀ t : ℝ, s ≤ t → (P t - P s).PosSemidef) ∧
      ∃ Pinf : Matrix (Fin n) (Fin n) ℝ,
        Tendsto P atTop (nhds Pinf) ∧ Pinf.PosSemidef ∧
        Pinf * B * R⁻¹ * Bᵀ * Pinf - Pinf * A - Aᵀ * Pinf - Q = 0 ∧
        let F : Matrix (Fin m) (Fin n) ℝ := -R⁻¹ * Bᵀ * Pinf
        (∀ x : EuclideanSpace ℝ (Fin n), ∃ ξF : ℝ → EuclideanSpace ℝ (Fin n),
          IsAdmissibleTrajectory A B x (fun t => F.toEuclideanLin (ξF t)) ξF ∧
          infiniteHorizonCost Q R (fun t => F.toEuclideanLin (ξF t)) ξF =
            ENNReal.ofReal (inner ℝ x (Pinf.toEuclideanLin x)) ∧
          ∀ (ω : ℝ → EuclideanSpace ℝ (Fin m)) (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
            IsAdmissibleTrajectory A B x ω ξ →
            ENNReal.ofReal (inner ℝ x (Pinf.toEuclideanLin x)) ≤ infiniteHorizonCost Q R ω ξ ∧
            (infiniteHorizonCost Q R ω ξ = ENNReal.ofReal (inner ℝ x (Pinf.toEuclideanLin x)) →
              ω =ᵐ[volume.restrict (Ici 0)] fun t => F.toEuclideanLin (ξF t))) ∧
        (Q.PosDef → Pinf.PosDef ∧
          ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
            (∀ t ∈ Ici 0, HasDerivWithinAt ξ
              ((A + B * F).toEuclideanLin (ξ t)) (Ici 0) t) →
            Tendsto ξ atTop (nhds 0))

end MathlibExt.Analysis.Control.InfiniteHorizonLinearQuadraticControlWanted
