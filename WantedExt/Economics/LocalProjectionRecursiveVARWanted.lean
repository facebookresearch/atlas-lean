/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open MeasureTheory
open scoped MeasureTheory InnerProductSpace ENNReal

namespace MathlibExt.Economics.LocalProjectionRecursiveVARWanted

/-- Index of `x_t` in `w_t`: entry `n_r` (0-based), i.e. the `(n_r+1)`-st entry. -/
noncomputable def xIdx (n_r n_q : ℕ) : Fin (n_r + 2 + n_q) :=
  ⟨n_r, by omega⟩

/-- Index of `y_t` in `w_t`: entry `n_r+1` (0-based), i.e. the `(n_r+2)`-nd entry. -/
noncomputable def yIdx (n_r n_q : ℕ) : Fin (n_r + 2 + n_q) :=
  ⟨n_r + 1, by omega⟩

/-- Indices of `r_t`: the first `n_r` entries of `w_t` (possibly empty). -/
noncomputable def rIdx (n_r n_q : ℕ) (i : Fin n_r) : Fin (n_r + 2 + n_q) :=
  Fin.castLE (by omega) i

/-- Indices of `q_t`: the last `n_q` entries of `w_t` (possibly empty). -/
noncomputable def qIdx (n_r n_q : ℕ) (i : Fin n_q) : Fin (n_r + 2 + n_q) :=
  Fin.natAdd (n_r + 2) i

/-- Constant `1` as an `L^2` element. -/
noncomputable def oneL2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Ω →₂[μ] ℝ :=
  MemLp.toLp (1 : Ω → ℝ) (MeasureTheory.memLp_const 1)

/-- Generators of the VAR past subspace at `t`: `1` and all `w_τ` with `τ < t`. -/
noncomputable def pastSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n_r n_q : ℕ)
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ) :
    Set (Ω →₂[μ] ℝ) :=
  {v | v = oneL2 μ ∨ ∃ τ : ℤ, τ < t ∧ ∃ j, v = w τ j}

/-- Generators of `H'_t`: `1`, the entries of `r_t`, and all `w_τ` with `τ < t`. -/
noncomputable def lpSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n_r n_q : ℕ)
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ) :
    Set (Ω →₂[μ] ℝ) :=
  {v | v = oneL2 μ ∨ (∃ i : Fin n_r, v = w t (rIdx n_r n_q i)) ∨
    ∃ τ : ℤ, τ < t ∧ ∃ j, v = w τ j}

/-- Closed past subspace used by the VAR projection at `t`. -/
noncomputable def pastClosed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n_r n_q : ℕ)
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ) :
    ClosedSubmodule ℝ (Ω →₂[μ] ℝ) :=
  ⟨(Submodule.span ℝ (pastSet μ n_r n_q w t)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩

/-- `H'_t`: closed linear span of `1`, `r_t` and the past at `t`. -/
noncomputable def lpClosed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n_r n_q : ℕ)
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ) :
    ClosedSubmodule ℝ (Ω →₂[μ] ℝ) :=
  ⟨(Submodule.span ℝ (lpSet μ n_r n_q w t)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩

/-- Linear projection `E^*`: orthogonal projection onto a closed subspace of `L^2`. -/
noncomputable def projOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : ClosedSubmodule ℝ (Ω →₂[μ] ℝ)) (v : Ω →₂[μ] ℝ) : Ω →₂[μ] ℝ :=
  (K : Submodule ℝ (Ω →₂[μ] ℝ)).starProjection v

/-- VAR innovation `u_t = w_t - E^*(w_t | past)`, applied entrywise. -/
noncomputable def innov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ)
    (i : Fin (n_r + 2 + n_q)) : Ω →₂[μ] ℝ :=
  w t i - projOf μ (pastClosed μ n_r n_q w t) (w t i)

/-- LP innovation `x̃_t = x_t - E^*(x_t | r_t, past)`. -/
noncomputable def lpTilde {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (t : ℤ) : Ω →₂[μ] ℝ :=
  w t (xIdx n_r n_q) - projOf μ (lpClosed μ n_r n_q w t) (w t (xIdx n_r n_q))

/-- Mean of entry `i`, as the inner product of `1` against `w_0`. -/
noncomputable def meanOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ))
    (i : Fin (n_r + 2 + n_q)) : ℝ :=
  ⟪oneL2 μ, w 0 i⟫_ℝ

/-- Autocovariance at lag `h`, from demeaned `w_0` and `w_h`. -/
noncomputable def autocov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (h : ℤ)
    (i j : Fin (n_r + 2 + n_q)) : ℝ :=
  ⟪w 0 i - meanOf μ w i • oneL2 μ, w h j - meanOf μ w j • oneL2 μ⟫_ℝ

/-- Spectral density matrix at `ω`: Fourier transform of the autocovariances. -/
noncomputable def specMat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)) (ω : ℝ) :
    Matrix (Fin (n_r + 2 + n_q)) (Fin (n_r + 2 + n_q)) ℂ :=
  fun i j => (1 / (2 * Real.pi) : ℝ) *
    ∑' h : ℤ, ((autocov μ w h i j : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (h : ℂ) * (ω : ℂ))

/-- Time-series setting for local projections and recursive VARs: `w_t = (r_t, x_t, y_t, q_t)`
in `L^2`, its VAR(∞) coefficients `A`, inverse coefficients `C`, intercept `c`, innovation
covariance `covU` and Cholesky factor `cholB`, with the source's Assumption 1 (stationarity,
pure nondeterminism, nonsingular spectrum, summable Wold coefficients via `C`), the VAR(∞)
projection with `L^2` convergence and invertible lag polynomial, positive definite `covU`,
positive LP-innovation variance, and the Cholesky factorization. -/
structure VARTimeSeriesSetting (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n_r n_q : ℕ) where
  w : ℤ → Fin (n_r + 2 + n_q) → (Ω →₂[μ] ℝ)
  A : ℕ → Matrix (Fin (n_r + 2 + n_q)) (Fin (n_r + 2 + n_q)) ℝ
  C : ℕ → Matrix (Fin (n_r + 2 + n_q)) (Fin (n_r + 2 + n_q)) ℝ
  c : Fin (n_r + 2 + n_q) → ℝ
  covU : Matrix (Fin (n_r + 2 + n_q)) (Fin (n_r + 2 + n_q)) ℝ
  cholB : Matrix (Fin (n_r + 2 + n_q)) (Fin (n_r + 2 + n_q)) ℝ
  covStationary :
    (∀ t h : ℤ, ∀ i j, ⟪w t i, w (t + h) j⟫_ℝ = ⟪w 0 i, w h j⟫_ℝ) ∧
    (∀ t : ℤ, ∀ i, ⟪oneL2 μ, w t i⟫_ℝ = ⟪oneL2 μ, w 0 i⟫_ℝ)
  purelyNondeterministic :
    ∀ v : Ω →₂[μ] ℝ, (∀ t : ℤ, v ∈ pastClosed μ n_r n_q w t) →
      ∃ c0 : ℝ, v = c0 • oneL2 μ
  spectralNonsingular :
    Summable (fun h : ℤ => ∑ i, ∑ j, |autocov μ w h i j|) ∧
    ∀ ω : ℝ, (specMat μ w ω).det ≠ 0
  varZero : A 0 = 0
  varProjection : ∀ t : ℤ, ∀ i,
    HasSum (fun ℓ : ℕ => ∑ j, A ℓ i j • w (t - (ℓ : ℤ)) j)
      (projOf μ (pastClosed μ n_r n_q w t) (w t i) - c i • oneL2 μ)
  varC0 : C 0 = 1
  varInverse : ∀ m : ℕ,
    C (m + 1) = ∑ ℓ ∈ Finset.range (m + 1), A (ℓ + 1) * C (m - ℓ)
  varInverseSummable : Summable (fun ℓ : ℕ => ∑ i, ∑ j, |C ℓ i j|)
  innovationCovariance :
    (∀ t : ℤ, ∀ i j, covU i j = ⟪innov μ w t i, innov μ w t j⟫_ℝ) ∧
    covU.PosDef
  lpInnovationPositive : ∀ t : ℤ, 0 < ⟪lpTilde μ w t, lpTilde μ w t⟫_ℝ
  choleskyFactorization :
    covU = cholB * cholB.transpose ∧ cholB.IsLowerTriangular ∧
    ∀ i, 0 < cholB i i

/-- Recursive structural shock `η_t = B⁻¹ u_t`, applied entrywise. -/
noncomputable def structShock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n_r n_q : ℕ}
    (S : VARTimeSeriesSetting Ω μ n_r n_q) (t : ℤ)
    (i : Fin (n_r + 2 + n_q)) : Ω →₂[μ] ℝ :=
  ∑ j, (S.cholB⁻¹ i j) • innov μ S.w t j

/-- **Local-projection and recursive-VAR impulse responses.** Given `S` and time `t`, the pair
`(β, θ)`: `β_h` is the coefficient of `x_t` in the linear projection of `y_{t+h}` onto
`x_t` and `H'_t`, written `β_h x_t + v_h` with `v_h ∈ H'_t` of the equation-(1) form
`μ + γ'r_t + Σ δ w` and residual orthogonal to `x_t` and `H'_t`, uniquely determined;
`θ_h` is the `(n_r+2)`-nd row of `C_h` times the `(n_r+1)`-st column of `B`. Controls `r_t`
come first (`rIdx`), then `x_t` (`xIdx`), `y_t` (`yIdx`), then `q_t` (`qIdx`); `r` and `q`
may be empty. The probability space supplies the source's finiteness; no Gaussianity is
assumed. Wold summability is `varInverseSummable` for `C` via inversion.

Source: M. Plagborg-Møller and C. K. Wolf, "Local projections and VARs estimate the same
impulse responses", Econometrica 89(2):955–980, 2021,
https://doi.org/10.3982/ECTA17813: Section 2.1, Assumptions 1–2, equations (1) and (3),
Definitions 1–2 and footnotes 9 and 11. -/
def_wanted localProjectionRecursiveVARImpulseResponses
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n_r n_q : ℕ} (S : VARTimeSeriesSetting Ω μ n_r n_q) (t : ℤ) :
    { p : (ℕ → ℝ) × (ℕ → ℝ) //
      (∀ h : ℕ, ∃ v : Ω →₂[μ] ℝ, v ∈ lpClosed μ n_r n_q S.w t ∧
        ∃ mu : ℝ, ∃ gamma : Fin n_r → ℝ,
          ∃ delta : ℕ → Fin (n_r + 2 + n_q) → ℝ,
            (∀ j, delta 0 j = 0) ∧
            HasSum (fun ℓ : ℕ => ∑ j, delta ℓ j • S.w (t - (ℓ : ℤ)) j)
              (v - mu • oneL2 μ - ∑ i, gamma i • S.w t (rIdx n_r n_q i)) ∧
            ∀ z ∈ (Submodule.span ℝ {S.w t (xIdx n_r n_q)} ⊔
              (lpClosed μ n_r n_q S.w t : Submodule ℝ (Ω →₂[μ] ℝ))),
              ⟪S.w (t + (h : ℤ)) (yIdx n_r n_q) -
                (p.1 h • S.w t (xIdx n_r n_q) + v), z⟫_ℝ = 0) ∧
      (∀ a b : ℝ, ∀ v v' : Ω →₂[μ] ℝ, v ∈ lpClosed μ n_r n_q S.w t →
        v' ∈ lpClosed μ n_r n_q S.w t →
        a • S.w t (xIdx n_r n_q) + v = b • S.w t (xIdx n_r n_q) + v' →
        a = b) ∧
      (∀ h : ℕ, p.2 h =
        (fun k => S.C h (yIdx n_r n_q) k) ⬝ᵥ (fun k => S.cholB k (xIdx n_r n_q))) }

end MathlibExt.Economics.LocalProjectionRecursiveVARWanted
