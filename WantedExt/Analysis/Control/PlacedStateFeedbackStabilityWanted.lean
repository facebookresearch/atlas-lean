/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
public import MathlibExt.ControlTheory.Realization.TransferMatrixFractions

/-!
# Wanted: closed-loop stability of placed state feedback, and hidden cancellations

State feedback `u = -kᵀ x` that places the closed-loop characteristic polynomial
`det(sI - (A - b kᵀ))` at a polynomial with all roots in the open left half-plane (in the open
unit disc) makes every solution of the closed loop decay exponentially (geometrically). For a
scalar plant this is the gain range `a - b k < 0` (`|a - b k| < 1`). Input-output stability of
the loop does not imply internal stability: a controller can cancel an unstable plant pole, and
the cancelled mode remains an eigenvalue of the closed-loop state matrix. If the loop through
the direct feedthroughs is singular, the loop equations do not determine the output, so the
interconnection is not well posed.

Transfer functions are the entries of `ControlTheory.RatMatrix.rationalTransferMatrix`, the
transfer matrix `C (sI - A)⁻¹ B + D` of a realization as a matrix of rational functions. A
solution of a continuous-time system is a function with derivative within `[0, ∞)` at every
nonnegative time, and vectors carry the sup norm of `Fin N → ℝ`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd
  ed., Texts in Applied Mathematics 6, Springer, 1998: Section 5.1, Theorem 13, the
  pole-shifting theorem (p. 186), and Appendix C.5, Proposition C.5.1 and Definition C.5.2
  (pp. 491–492), exponential stability of linear differential and difference equations.
* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
  Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition v3.1.5, Section 7.2
  (stabilization and eigenvalue assignment by state feedback) and Section 12.1, Example 12.1
  (p. 12-5): with `P = 1/(s - a)` and `C = k (s - a)/s`, the loop transfer function `k/s` hides
  the unstable pole, which appears in another closed-loop transfer function.
-/

open Polynomial Matrix Set Filter

namespace WantedExt.Analysis.Control.PlacedStateFeedbackStabilityWanted

open ControlTheory.RatMatrix

/-- **Closed-loop stability of placed state feedback, and hidden cancellations.**

1. *Placed state feedback is internally stable.* Let `A ∈ ℝ^{N × N}` and `b ∈ ℝ^N` satisfy the
   Kalman rank condition `span {A^i b : i < N} = ℝ^N`, let `P` be a monic real polynomial of
   degree `N`, and let `k ∈ ℝ^N` satisfy `det(sI - (A - b kᵀ)) = P(s)`. If every complex root
   of `P` has negative real part (`Polynomial.IsHurwitz`), there are `M, c > 0` with
   `‖x(t)‖ ≤ M e^{-c t} ‖x(0)‖` for every solution of `ẋ = (A - b kᵀ) x` and all `t ≥ 0`. If
   every complex root of `P` has modulus less than `1`, there are `M > 0` and `0 ≤ r < 1` with
   `‖x(t)‖ ≤ M r^t ‖x(0)‖` for every solution of `x(t + 1) = (A - b kᵀ) x(t)`. The Kalman rank
   condition, monicity and degree are the setting in which such `k` exist (the pole-shifting
   theorem); the conclusions use only the equation for the characteristic polynomial.
2. *Scalar gain range.* For real `a`, `b`, `k`, the closed loop `ẋ = (a - b k) x` is
   exponentially stable, in the sense of part 1, if and only if `a - b k < 0`, and
   `x(t + 1) = (a - b k) x(t)` is exponentially stable (its solutions decay geometrically) if
   and only if `|a - b k| < 1`.
3. *An unstable cancellation stays unstable.* The plant `ẋ = x + u`, `y = x` has transfer
   function `1/(s - 1)`, and the controller `ẋ_K = -x_K + e`, `u = -2 x_K + e` has transfer
   function `(s - 1)/(s + 1)`. With `e = r - y`, the loop transfer function is `1/(s + 1)`, the
   transfer function from `r` to `y` is `1/(s + 2)` (both as `L/(1 + L)` and as the transfer
   function of the closed-loop realization), and the closed-loop state `(x, x_K)` obeys
   `ẋ_cl = A_cl x_cl + (1, 1) r`, `y = (1, 0) x_cl` with `A_cl = [[0, -2], [-1, -1]]`. Both
   transfer functions have their only pole in the open left half-plane, but
   `det(sI - A_cl) = (s - 1)(s + 2)`, so `A_cl` has the unstable eigenvalue `1`.
4. *A singular loop.* For a plant with output `y = C x + D u` and a controller with output
   `u = C_K x_K + D_K e`, closed by `e = r - y`, the loop equations hold exactly when
   `(I + D D_K) y = C x + D C_K x_K + D D_K r` and `u = C_K x_K + D_K (r - y)`. If `I + D D_K`
   is singular, then for every `x`, `x_K` and `r` neither this equation nor the loop equations
   have a unique solution, so the interconnection is not well posed. For instance, the scalar
   feedthroughs `D = 1` and `D_K = -1` give the singular `I + D D_K = 0`.

Source: Sontag (1998), Section 5.1, Theorem 13 (p. 186), for the existence of the gains of
part 1, and Appendix C.5, Proposition C.5.1 and Definition C.5.2 (pp. 491–492), for its
continuous- and discrete-time decay conclusions; Åström and Murray (2021), Section 7.2, for
stabilization by eigenvalue assignment, and Section 12.1, Example 12.1 (p. 12-5), for the hidden
unstable cancellation. The numerical example of part 3,
the scalar case of part 2 and the singular loop of part 4 are derived here. -/
public theorem_wanted placedStateFeedback_stability_and_hiddenCancellation :
    (∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ),
      Submodule.span ℝ {x | ∃ i < N, x = (A ^ i) *ᵥ b} = ⊤ →
      ∀ P : ℝ[X], P.Monic → P.natDegree = N → ∀ k : Fin N → ℝ,
        (A - vecMulVec b k).charpoly = P →
        (P.IsHurwitz → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ ξ : ℝ → Fin N → ℝ,
          (∀ t, 0 ≤ t → HasDerivWithinAt ξ ((A - vecMulVec b k) *ᵥ ξ t) (Ici 0) t) →
            ∀ t, 0 ≤ t → ‖ξ t‖ ≤ M * Real.exp (-(c * t)) * ‖ξ 0‖) ∧
        ((∀ z : ℂ, aeval z P = 0 → ‖z‖ < 1) → ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
          ∀ ξ : ℕ → Fin N → ℝ, (∀ t, ξ (t + 1) = (A - vecMulVec b k) *ᵥ ξ t) →
            ∀ t, ‖ξ t‖ ≤ M * r ^ t * ‖ξ 0‖)) ∧
    (∀ a b k : ℝ,
      ((∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ ξ : ℝ → ℝ,
          (∀ t, 0 ≤ t → HasDerivWithinAt ξ ((a - b * k) * ξ t) (Ici 0) t) →
            ∀ t, 0 ≤ t → |ξ t| ≤ M * Real.exp (-(c * t)) * |ξ 0|) ↔ a - b * k < 0) ∧
      ((∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧ ∀ ξ : ℕ → ℝ,
          (∀ t, ξ (t + 1) = (a - b * k) * ξ t) → ∀ t, |ξ t| ≤ M * r ^ t * |ξ 0|) ↔
        |a - b * k| < 1)) ∧
    (let G : RatFunc ℝ := rationalTransferMatrix !![(1 : ℝ)] !![1] !![1] !![0] 0 0
     let K : RatFunc ℝ := rationalTransferMatrix !![(-1 : ℝ)] !![1] !![-2] !![1] 0 0
     let Acl : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; -1, -1]
     G = (RatFunc.X - 1)⁻¹ ∧ K = (RatFunc.X - 1) / (RatFunc.X + 1) ∧
       G * K = (RatFunc.X + 1)⁻¹ ∧ G * K / (1 + G * K) = (RatFunc.X + 2)⁻¹ ∧
       rationalTransferMatrix Acl !![1; 1] !![1, 0] 0 0 0 = (RatFunc.X + 2)⁻¹ ∧
       (∀ x xK r : ℝ,
         let y := x
         let e := r - y
         let u := -2 * xK + e
         ![x + u, -xK + e] = Acl *ᵥ ![x, xK] + r • ![1, 1] ∧ ![y] = !![1, 0] *ᵥ ![x, xK]) ∧
       Acl.charpoly = (X - 1) * (X + 2) ∧ Module.End.HasEigenvalue (toLin' Acl) 1) ∧
    (∀ (n nK m p : ℕ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
      (CK : Matrix (Fin m) (Fin nK) ℝ) (DK : Matrix (Fin m) (Fin p) ℝ),
      (1 + D * DK).det = 0 → ∀ (x : Fin n → ℝ) (xK : Fin nK → ℝ) (r : Fin p → ℝ),
        (∀ (y : Fin p → ℝ) (u : Fin m → ℝ),
          (y = C *ᵥ x + D *ᵥ u ∧ u = CK *ᵥ xK + DK *ᵥ (r - y)) ↔
            ((1 + D * DK) *ᵥ y = C *ᵥ x + D *ᵥ (CK *ᵥ xK) + (D * DK) *ᵥ r ∧
              u = CK *ᵥ xK + DK *ᵥ (r - y))) ∧
        (¬ ∃! y : Fin p → ℝ, (1 + D * DK) *ᵥ y = C *ᵥ x + D *ᵥ (CK *ᵥ xK) + (D * DK) *ᵥ r) ∧
        ¬ ∃! yu : (Fin p → ℝ) × (Fin m → ℝ),
          yu.1 = C *ᵥ x + D *ᵥ yu.2 ∧ yu.2 = CK *ᵥ xK + DK *ᵥ (r - yu.1)) ∧
    (1 + !![(1 : ℝ)] * !![-1] : Matrix (Fin 1) (Fin 1) ℝ).det = 0

end WantedExt.Analysis.Control.PlacedStateFeedbackStabilityWanted
