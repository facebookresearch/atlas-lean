/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Piecewise-constant spectral dynamics of the time-varying dynamic network

Jiang et al. (2022) model the activity `X(t)` of `d` brain regions on `[0, T]` by the linear
ODE `X' = A(t) X` with `A(t) = U Λ(t) U⁻¹`, where `U` is a fixed invertible (possibly
complex) matrix of stationary spatial modes and `Λ(t)` is a diagonal matrix of eigenvalues
that is constant on each segment between brain-state switching times
`0 = τ₀ < τ₁ < … < τₘ < τₘ₊₁ = T`. The rank stays below `r ≪ d`, with the same `r`
active modes (the first `r` columns of `U`) in every segment and all other eigenvalues zero.
On each segment the ODE has constant coefficients, so it is solved by the matrix
exponential, which the fixed eigendecomposition diagonalizes into independent complex
exponentials with growth rates `γⱼ = Re λⱼ` and oscillation frequencies `fⱼ = Im λⱼ / 2π`;
all segment matrices share the eigenvectors `U` and hence commute, so chaining the
segments gives a single exponential of the summed generators. Projecting onto the `r`
active mode coordinates `X̃ = (U⁻¹)ᵣ X` decouples the system into `r` scalar equations
`X̃ⱼ' = λⱼ(t) X̃ⱼ`, and each `log |X̃ⱼ|` is piecewise linear with slope `Re λⱼ(t)`.

Sources: F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj, S. Nagarajan,
"Time-varying dynamic network model for dynamic resting state functional connectivity in
fMRI and MEG imaging", NeuroImage 254 (2022) 119131, Section 2.1, Eqs. (1)–(3) and (5),
and Eq. (7) in the proof of Proposition 1 (Appendix E.2),
https://doi.org/10.1016/j.neuroimage.2022.119131.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Biology.TimeVaryingDynamicNetworkWanted

open scoped Matrix

/-- The segment matrix `Aₖ = U Λₖ U⁻¹` for the diagonal `v = Λₖ` (Eq. (1)). -/
def segMatrix {d : ℕ} (U Uinv : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  U * Matrix.diagonal v * Uinv

/-- The mode coordinates `X̃(t)`: the first `r` entries of `U⁻¹ X(t)`, the coordinates of
`X` on the `r` active modes. -/
def modeCoords {d r : ℕ} (hr : r ≤ d) (Uinv : Matrix (Fin d) (Fin d) ℂ)
    (X : ℝ → Fin d → ℂ) (t : ℝ) : Fin r → ℂ :=
  fun j => (Uinv *ᵥ X t) (Fin.castLE hr j)

/-- The growth (or decay) rate `γⱼ = Re λⱼ` of mode `j` on a segment (Eq. (3)). -/
noncomputable def growthRate {S d : ℕ} (Λ : Fin S → Fin d → ℂ) (k : Fin S)
    (j : Fin d) : ℝ :=
  (Λ k j).re

/-- The oscillation frequency `fⱼ = Im λⱼ / 2π` of mode `j` on a segment, in cycles per
unit of `t` (Eq. (3)). -/
noncomputable def oscFreq {S d : ℕ} (Λ : Fin S → Fin d → ℂ) (k : Fin S)
    (j : Fin d) : ℝ :=
  (Λ k j).im / (2 * Real.pi)

/-- **Piecewise-constant spectral dynamics of the time-varying dynamic network**
(Jiang et al. 2022, Section 2.1, Eqs. (1)–(3) and (5), Proposition 1 and Eq. (7)).

Let `X(t)` be the activity of `d` brain regions with `X' = A(t) X` and
`A(t) = U Λ(t) U⁻¹` for a fixed invertible `U`, where the diagonal `Λ(t)` is constant on
each of the `S` segments between the switching times `τ`, consecutive diagonals differ,
and the last `d - r` diagonal entries vanish on every segment (the same `r` active modes
throughout). Then: on each segment, `X` is the diagonalized exponential applied to the
segment's initial value, spelled out as the sum of the `r` active complex-exponential
modes plus the constant zero-eigenvalue tail; across segments, `X(t)` is the exponential
of the summed generators applied to `X(0)`; and the mode coordinates satisfy the
decoupled system `X̃ⱼ' = λⱼ X̃ⱼ`, are continuous, and each `log |X̃ⱼ|` has slope `Re λⱼ`
on every segment interior when `X̃ⱼ(0) ≠ 0` (so the slope changes at a switch exactly
when `Re λⱼ` changes there).

`X` is stated complex-valued since `U` may be complex; the observation model
`Yⱼ = X(tⱼ) + εⱼ` is the paper's data setup for estimation and plays no role in the
dynamics. Continuity of `X`, which glues the segment solutions, is the standard
source-backed hypothesis.

Source: F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj, S. Nagarajan,
"Time-varying dynamic network model for dynamic resting state functional connectivity in
fMRI and MEG imaging", NeuroImage 254 (2022) 119131, Section 2.1, Eqs. (1)–(3) and (5),
and Eq. (7) in the proof of Proposition 1 (Appendix E.2),
https://doi.org/10.1016/j.neuroimage.2022.119131. -/
theorem_wanted spectral_solution {d r S : ℕ} (hrd : r ≤ d) (hS : 0 < S)
    (T : ℝ) (hT : 0 < T)
    (τ : Fin (S + 1) → ℝ) (hτ0 : τ 0 = 0) (hτT : τ (Fin.last S) = T)
    (hτ : StrictMono τ)
    (U Uinv : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uinv = 1)
    (hUinv : Uinv * U = 1)
    (Λ : Fin S → Fin d → ℂ) (Λt : ℝ → Fin d → ℂ)
    (hΛ : ∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t ≤ τ k.succ → Λt t = Λ k)
    (hΛne : ∀ (k : Fin S) (h : k.val + 1 < S), Λ k ≠ Λ ⟨k.val + 1, h⟩)
    (hzero : ∀ (k : Fin S) (j : Fin d), r ≤ j.val → Λ k j = 0)
    (hrank : ∀ (t : ℝ), Matrix.rank (segMatrix U Uinv (Λt t)) =
      Matrix.rank (Matrix.diagonal (Λt t)) ∧
      Matrix.rank (Matrix.diagonal (Λt t)) ≤ r)
    (X : ℝ → Fin d → ℂ)
    (hX : ∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt X ((segMatrix U Uinv (Λ k)) *ᵥ (X t)) t)
    (hXcont : Continuous X) :
    (∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t ≤ τ k.succ →
      X t = (U * Matrix.diagonal
        (fun j => Complex.exp (Λ k j * ((t - τ k.castSucc) : ℂ))) * Uinv) *ᵥ
        X (τ k.castSucc))
    ∧ (∀ (k : Fin S) (t : ℝ) (i : Fin d), τ k.castSucc < t → t ≤ τ k.succ →
      X t i
        = (∑ j : { j : Fin d // j.val < r },
            U i j.val * Complex.exp
              (((growthRate Λ k j.val : ℂ)
                + 2 * (Real.pi : ℂ) * (oscFreq Λ k j.val : ℂ) * Complex.I)
                * ((t - τ k.castSucc) : ℂ))
              * (Uinv *ᵥ X (τ k.castSucc)) j.val)
          + ∑ j : { j : Fin d // r ≤ j.val },
            U i j.val * (Uinv *ᵥ X (τ k.castSucc)) j.val)
    ∧ (∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t ≤ τ k.succ →
      X t = (NormedSpace.exp
        ((∑ l : { l : Fin S // l.val < k.val },
          ((τ l.val.succ - τ l.val.castSucc : ℝ) : ℂ) •
            segMatrix U Uinv (Λ l.val))
          + ((t - τ k.castSucc : ℝ) : ℂ) • segMatrix U Uinv (Λ k))) *ᵥ X 0)
    ∧ (∀ (k : Fin S) (j : Fin r) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt (fun s => modeCoords hrd Uinv X s j)
        (Λ k (Fin.castLE hrd j) * modeCoords hrd Uinv X t j) t)
    ∧ Continuous (modeCoords hrd Uinv X)
    ∧ (∀ (j : Fin r), modeCoords hrd Uinv X 0 j ≠ 0 →
      ∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt (fun s => Real.log ‖modeCoords hrd Uinv X s j‖)
        (Λ k (Fin.castLE hrd j)).re t)

end WantedExt.Biology.TimeVaryingDynamicNetworkWanted
