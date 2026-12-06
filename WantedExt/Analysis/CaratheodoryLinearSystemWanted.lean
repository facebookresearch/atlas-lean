/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

namespace MathlibExt.Analysis.ODE.Caratheodory

open MeasureTheory Set
open scoped Matrix.Norms.Operator

/-- **Carathéodory well-posedness of a linear system with integrable input.**
For constant real matrices `A` and `B`, `a < b`, an input `u` Lebesgue integrable on
`[a, b]`, and initial state `x₀`, the variation-of-constants trajectory
`x(t) = exp ((t - a) A) x₀ + ∫ s in a..t, exp ((t - s) A) B u(s)` is the unique
Carathéodory solution on `[a, b]`: it is absolutely continuous, has `x(a) = x₀`,
and satisfies `x' = A x + B u` almost everywhere. The equivalent integral equation
includes integrability of its right-hand side. For another integrable input `v`
and initial state `y₀`, any corresponding solutions `z` and `y` satisfy
`sup_[a,b] ‖z - y‖ ≤ exp ((b - a) ‖A‖) (‖x₀ - y₀‖ + ‖B‖ ∫ s in a..b, ‖u(s) - v(s)‖)`.
Coordinate spaces carry the sup norm and matrices its induced operator norm.
Functions are represented on `ℝ`; all solution conditions concern `[a, b]`.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix C.4, p. 488, formula (C.26),
<http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>.
The quantitative continuous-dependence estimate follows from integral Grönwall. -/
theorem_wanted well_posedness {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (a b : ℝ) (hab : a < b) (u : ℝ → Fin m → ℝ)
    (hu : IntegrableOn u (Icc a b)) (x₀ : Fin n → ℝ) :
    let Aₗ := matrixOperator A
    let Bₗ := matrixOperator B
    let x := variationOfConstants Aₗ Bₗ a u x₀
    (∀ z : ℝ → Fin n → ℝ,
      IsSolution Aₗ Bₗ a b u x₀ z ↔
        IntervalIntegrable (fun s ↦ A.mulVec (z s) + B.mulVec (u s)) volume a b ∧
          ∀ t ∈ Icc a b,
            z t = x₀ + ∫ s in a..t, A.mulVec (z s) + B.mulVec (u s)) ∧
    IsSolution Aₗ Bₗ a b u x₀ x ∧
    (∀ y : ℝ → Fin n → ℝ, IsSolution Aₗ Bₗ a b u x₀ y → EqOn y x (Icc a b)) ∧
    (∀ t ∈ Icc a b,
      x t = (NormedSpace.exp ((t - a) • A)).mulVec x₀ +
        ∫ s in a..t, (NormedSpace.exp ((t - s) • A)).mulVec (B.mulVec (u s))) ∧
    (∀ (v : ℝ → Fin m → ℝ) (y₀ : Fin n → ℝ) (z y : ℝ → Fin n → ℝ),
      IntegrableOn v (Icc a b) →
      IsSolution Aₗ Bₗ a b u x₀ z → IsSolution Aₗ Bₗ a b v y₀ y →
      sSup ((fun t ↦ ‖z t - y t‖) '' Icc a b) ≤ Real.exp ((b - a) * ‖A‖) *
        (‖x₀ - y₀‖ + ‖B‖ * ∫ s in a..b, ‖u s - v s‖))

end MathlibExt.Analysis.ODE.Caratheodory
