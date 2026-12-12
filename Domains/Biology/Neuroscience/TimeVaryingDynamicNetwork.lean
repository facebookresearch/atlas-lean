/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp

/-!
# The time-varying dynamic network model

Jiang et al. (2022) model the activity `X(t) ∈ ℝ^d` of `d` brain regions by `X' = A(t) X` with
`A(t) = U Λ(t) U⁻¹`, for a fixed invertible matrix `U` of spatial modes and a diagonal matrix
`Λ(t)` of eigenvalues `λ₁(t), …, λ_d(t)` that is constant on each segment between brain-state
switching times. This file defines the segment matrix, the coordinates of a state on the first
`r` modes, and the growth rate and oscillation frequency of an eigenvalue.

## References

* F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj and S. Nagarajan, "Time-varying dynamic
  network model for dynamic resting state functional connectivity in fMRI and MEG imaging",
  NeuroImage 254 (2022) 119131, §§2.1–2.2 and 2.3.4,
  https://doi.org/10.1016/j.neuroimage.2022.119131.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork

open scoped Matrix

/-- **Segment matrix.** For `d × d` matrices `U` and `Uinv` and a vector `v = (λ₁, …, λ_d)`, the
matrix `U diag(λ₁, …, λ_d) Uinv`. When `Uinv = U⁻¹` it is the segment matrix `A = U Λ U⁻¹`.

Source: Jiang et al. (2022), "Time-varying dynamic network model for dynamic resting state
functional connectivity in fMRI and MEG imaging", NeuroImage 254, 119131, §2.1, the unnumbered
display after Eq. (2). -/
def segMatrix {d : ℕ} (U Uinv : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  U * Matrix.diagonal v * Uinv

/-- **Mode coordinates.** For `r ≤ d`, a `d × d` matrix `Uinv` and a trajectory `X(t) ∈ ℂ^d`, the
vector `X̃(t) ∈ ℂ^r` of the first `r` entries of `Uinv X(t)`. When `Uinv = U⁻¹` these are the
coordinates of `X(t)` on the first `r` columns of `U`.

Source: Jiang et al. (2022), "Time-varying dynamic network model for dynamic resting state
functional connectivity in fMRI and MEG imaging", NeuroImage 254, 119131, §2.3.4, Eq. (5). -/
def modeCoords {d r : ℕ} (hr : r ≤ d) (Uinv : Matrix (Fin d) (Fin d) ℂ)
    (X : ℝ → Fin d → ℂ) (t : ℝ) : Fin r → ℂ :=
  fun j => (Uinv *ᵥ X t) (Fin.castLE hr j)

/-- **Growth rate.** For eigenvalues `Λ k = (λ₁, …, λ_d)` on each segment `k`, the real part
`γⱼ = Re λⱼ` of the `j`-th eigenvalue on segment `k`, the growth (or, when negative, decay) rate
of mode `j` there.

Source: Jiang et al. (2022), "Time-varying dynamic network model for dynamic resting state
functional connectivity in fMRI and MEG imaging", NeuroImage 254, 119131, §2.2, Eq. (3). -/
noncomputable def growthRate {S d : ℕ} (Λ : Fin S → Fin d → ℂ) (k : Fin S)
    (j : Fin d) : ℝ :=
  (Λ k j).re

/-- **Oscillation frequency.** For eigenvalues `Λ k = (λ₁, …, λ_d)` on each segment `k`, the
frequency `fⱼ = Im λⱼ / 2π` of the `j`-th eigenvalue on segment `k`, in cycles per unit of
time.

Source: Jiang et al. (2022), "Time-varying dynamic network model for dynamic resting state
functional connectivity in fMRI and MEG imaging", NeuroImage 254, 119131, §2.2, Eq. (3). -/
noncomputable def oscFreq {S d : ℕ} (Λ : Fin S → Fin d → ℂ) (k : Fin S)
    (j : Fin d) : ℝ :=
  (Λ k j).im / (2 * Real.pi)

/-- **Eigenvalue from growth rate and frequency.** Every eigenvalue `λⱼ` on a segment is its
growth rate plus `2π i` times its oscillation frequency: `λⱼ = γⱼ + 2π i fⱼ`.

Source: Jiang et al. (2022), "Time-varying dynamic network model for dynamic resting state
functional connectivity in fMRI and MEG imaging", NeuroImage 254, 119131, §2.2, Eq. (3). -/
theorem growthRate_add_oscFreq {S d : ℕ} (Λ : Fin S → Fin d → ℂ) (k : Fin S) (j : Fin d) :
    (growthRate Λ k j : ℂ) + 2 * (Real.pi : ℂ) * (oscFreq Λ k j : ℂ) * Complex.I = Λ k j := by
  unfold growthRate oscFreq
  have h : 2 * Real.pi * ((Λ k j).im / (2 * Real.pi)) = (Λ k j).im := by
    field_simp [Real.pi_ne_zero]
  generalize (Λ k j).im / (2 * Real.pi) = f at h ⊢
  apply Complex.ext
  · simp
  · simpa using h

end Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork
