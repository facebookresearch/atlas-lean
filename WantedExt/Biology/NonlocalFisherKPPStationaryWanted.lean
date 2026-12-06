/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Only constant bounded stationary states for the nonlocal Fisher–KPP equation

The nonlocal Fisher–KPP equation `u_t = Δu + μu(1 - φ ∗ u)` on `ℝᵈ` models a population
whose per-capita growth is limited by competition with neighbors weighted by a kernel `φ`.
After the rescaling `x̃ = σx` with `μ = σ²`, its stationary equation becomes
`0 = Δu + u(1 - φ_σ ∗ u)` with `φ_σ(x) = σ⁻ᵈ φ(x / σ)`, concentrating to a Dirac mass
as `σ → 0`. For small nonlocality, the only nonnegative bounded classical solutions with
an a priori `C²_b` bound are the constants `u ≡ 0` and `u ≡ 1`.
-/

@[expose] public section

namespace WantedExt.Biology.NonlocalFisherKPPStationaryWanted

open MeasureTheory Laplacian
open scoped Convolution

/-- Assumption (A) on the competition kernel `φ : ℝᵈ → ℝ`: `φ` is integrable (in `L¹`),
nonnegative, and normalized to `∫ φ = 1`. -/
structure IsAdmissibleKernel (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  integrable : Integrable φ volume
  nonneg : ∀ x, 0 ≤ φ x
  integral_eq_one : ∫ x, φ x ∂volume = 1

/-- Rescaled kernel `φ_σ(x) = σ⁻ᵈ φ(x / σ)` for `σ > 0`, concentrating to a Dirac mass as
`σ → 0⁺`. Totalized at `σ = 0`, where `nonlocalTerm` uses the local value `u x` instead. -/
noncomputable def scaledKernel (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => (σ ^ d)⁻¹ * φ (σ⁻¹ • x)

open Classical in
/-- Nonlocal competition term: `φ_σ ∗ u` for `σ ≠ 0`, and the local value `u x` at
`σ = 0`, where the rescaled stationary equation becomes the local Fisher–KPP equation
`0 = Δu + u (1 - u)`. -/
noncomputable def nonlocalTerm (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => if σ = 0 then u x else (scaledKernel d φ σ ⋆ u) x

/-- `C²_b` bound `‖u‖_{C²_b} ≤ K`: `u` is twice continuously differentiable, and `u`, its
derivative and its second derivative are pointwise bounded by `K` in absolute value and
operator norm respectively. This is the a priori bound of the source, up to the norm
convention on the three components; the thresholds `σ₀` and `μ₀` depend on `K`. -/
structure IsC2Bounded (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 u
  bound : ∀ x, |u x| ≤ K
  bound_deriv : ∀ x, ‖fderiv ℝ u x‖ ≤ K
  bound_deriv2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K

/-- Stationary rescaled nonlocal Fisher–KPP equation `0 = Δu + u (1 - φ_σ ∗ u)` on `ℝᵈ`.
At `σ = 0` this is the local stationary Fisher–KPP equation `0 = Δu + u (1 - u)`. -/
def IsStationarySolution (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (Δ u) x + u x * (1 - nonlocalTerm d φ σ u x) = 0

/-- Stationary unscaled nonlocal Fisher–KPP equation `0 = Δu + μu(1 - φ ∗ u)` on `ℝᵈ`, with
the unscaled kernel `φ`. Under `x̃ = σx` with `μ = σ²` this rescales to
`IsStationarySolution`. -/
def IsStationarySolutionMu (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (Δ u) x + μ * u x * (1 - (φ ⋆ u) x) = 0

/-- **Only constant bounded stationary states for small nonlocality** (Achleitner–Kuehn,
Theorem 2.1). Assume (A): `φ ∈ L¹(ℝᵈ)`, `φ ≥ 0`, `∫ φ = 1`. For every `K > 1` there
is `σ₀ > 0` (equivalently `μ₀ > 0`) such that, for `σ ∈ [0, σ₀]` (respectively
`μ ∈ (0, μ₀]`), the only nonnegative bounded classical solutions `u ∈ C²_b(ℝᵈ)` with
`‖u‖_{C²_b} ≤ K` of the stationary nonlocal Fisher–KPP equation are `u ≡ 0` and `u ≡ 1`.

The first conjunct is the rescaled form `0 = Δu + u (1 - φ_σ ∗ u)` with
`φ_σ(x) = σ⁻ᵈ φ(x / σ)`; at `σ = 0` the competition term is the local value `u x`. The
second conjunct is the unscaled form `0 = Δu + μu(1 - φ ∗ u)`; the two are related by
`x̃ = σx` with `μ = σ²`. The `C²_b` bound is `IsC2Bounded`: `u` is `C²` and `u`, `Du`,
`D²u` are each bounded by `K`.

For `d = 1` and kernels with `φ(0) > 0`, `∇φ ∈ C_b` and a finite second moment,
Berestycki–Nadin–Perthame–Ryzhik had shown the same conclusion without the a priori `C²_b`
bound; this theorem extends it to all dimensions under integrability alone.

Source: Franz Achleitner and Christian Kuehn, "On Bounded Positive Stationary Solutions
for a Nonlocal Fisher-KPP Equation", arXiv:1307.3480v4 (2014), assumption (A), equations (3),
(5) and (6), Theorem 2.1 (Theorem 1.1 there is the `d = 1` result of Berestycki et al.);
published in Nonlinear Anal. 112 (2015) 15–29, https://doi.org/10.1016/j.na.2014.09.004. -/
public theorem_wanted stationary_onlyConstants {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsAdmissibleKernel d φ) :
    (∀ K : ℝ, 1 < K → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ u x) → IsC2Bounded d u K →
        IsStationarySolution d φ σ u → (∀ x, u x = 0) ∨ (∀ x, u x = 1)) ∧
    (∀ K : ℝ, 1 < K → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ u x) → IsC2Bounded d u K →
        IsStationarySolutionMu d φ μ u → (∀ x, u x = 0) ∨ (∀ x, u x = 1))

end WantedExt.Biology.NonlocalFisherKPPStationaryWanted
