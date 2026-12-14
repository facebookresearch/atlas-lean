/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DelayedDiffusiveKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectrum of a diffusive neural field with exponential kernels

Spek, Kuznetsov and van Gils study the neural field
`∂ₜu = d ∂ₓ²u - α u + α ∫ J(x, x') S(u(t - τ(x, x'), x')) dx'` on `Ω = [-1, 1]` with no-flux
boundary conditions, as the delay equation `u̇ = B u + G(uₜ)` on the history space
`X = C([-h, 0]; C(Ω))`, with `B q = d q'' - α q` on `D(B) = {q ∈ C²(Ω) : q'(±1) = 0}`. For the
connectivity `J(x, x') = Σⱼ ηⱼ e^{-μⱼ |x - x'|}` and the delay `τ(x, x') = τ₀ + |x - x'|` they
reduce the eigenvalues of the generator `A` of the linearized semigroup to a characteristic
equation on `C(Ω)`, and, with diffusion, to a determinant condition on two finite matrices.

This file sets up that setting on complex histories, reusing the single-kernel field of
`Domains.Biology.Neuroscience.DelayedDiffusiveKernel`: one `Field` for each exponential kernel,
with a common offset `τ₀`, horizon `h`, leak `α` and diffusion `d`.

## Main definitions

* `ExpKernelField`: the parameters, with `α > 0`, `d > 0`, decays `μⱼ > 0` and amplitudes
  `ηⱼ ≠ 0`.
* `delayedLinearization`: the linearization `DG(0)` for a firing law of slope `s` at zero, on
  complex histories.
* `IsLinearizedGeneratorPair`, `IsGeneratorEigenpair`: the generator `A` of the linearized
  semigroup, by its domain, and its eigenvectors.
* `characteristicResidual`: the characteristic operator `Δ(z) = z - B - K_z` on a profile.
* `kernelRate`, `kernelCoeff`, `characteristicPolynomial`, `evenBoundaryMatrix`,
  `oddBoundaryMatrix`, `hyperbolicProfile`: the quantities of the determinant condition.

## References

* [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
  (Theorems 25, 28 and 36, Section 3)][spek2020neural].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Domains.Biology.Neuroscience.DelayedDiffusiveKernel
open scoped Matrix

namespace Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum

/-- The **parameters of a diffusive neural field with `n` exponential kernels**: the connectivity
`J(x, x') = Σⱼ ηⱼ e^{-μⱼ |x - x'|}`, the delay `τ(x, x') = τ₀ + |x - x'|` with offset `τ₀ ≥ 0`, a
history horizon `h ≥ τ₀ + 2`, the leak `α > 0` and the diffusion `d > 0`, with nonzero amplitudes
`ηⱼ`. The decays `μⱼ` are positive, as the single-kernel `Field` of
`Domains.Biology.Neuroscience.DelayedDiffusiveKernel` takes them; the source states no sign for
them. The positive diffusion is the source's case of nontrivial diffusion, in which its
determinant condition is stated.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Section 3, pp. 24–25)][spek2020neural]. -/
structure ExpKernelField where
  /-- The number of exponential kernels. -/
  n : ℕ
  /-- The history horizon `h`. -/
  h : ℝ
  /-- The delay offset `τ₀`. -/
  offset : ℝ
  /-- The leak `α`. -/
  α : ℝ
  /-- The diffusion `d`. -/
  d : ℝ
  /-- The decays `μⱼ`. -/
  μ : Fin n → ℝ
  /-- The amplitudes `ηⱼ`. -/
  η : Fin n → ℝ
  /-- The delay offset is nonnegative. -/
  offset_nonneg : 0 ≤ offset
  /-- The horizon covers every delay `τ₀ + |x - x'| ≤ τ₀ + 2`. -/
  horizon : offset + 2 ≤ h
  /-- The decays are positive. -/
  decay_pos : ∀ j, 0 < μ j
  /-- The leak is positive. -/
  leak_pos : 0 < α
  /-- The diffusion is positive. -/
  diffusion_pos : 0 < d
  /-- The amplitudes are nonzero. -/
  amplitude_ne : ∀ j, η j ≠ 0

namespace ExpKernelField

-- The single-kernel field of the `j`-th exponential kernel, with the common offset, horizon,
-- leak and diffusion.
@[nolint docBlame, reducible]
def kernelField (K : ExpKernelField) (j : Fin K.n) : Field where
  h := K.h
  offset := K.offset
  α := K.α
  d := K.d
  μ := K.μ j
  η := K.η j
  offset_nonneg := K.offset_nonneg
  horizon := K.horizon
  decay_pos := K.decay_pos j

-- The horizon is nonnegative.
@[nolint docBlame]
theorem neg_h_nonpos (K : ExpKernelField) : -K.h ≤ 0 := by
  linarith [K.horizon, K.offset_nonneg]

-- The present time `θ = 0` of the history interval `[-h, 0]`.
@[nolint docBlame]
def presentTime (K : ExpKernelField) : Icc (-K.h) 0 := ⟨0, K.neg_h_nonpos, le_rfl⟩

end ExpKernelField

/-- The **linearization `DG(0)` of the delayed input** for a firing law of slope `s` at zero, on
complex histories: the sum over the kernels of the complex-linear variations of
`Domains.Biology.Neuroscience.DelayedDiffusiveKernel`, so that at every site
`DG(0) φ (x) = α s ∫ J(x, x') φ(-τ(x, x'), x') dx'`. For a continuous real firing law `S` with
`S'(0) = s` it extends to complex histories the derivative at zero of the nonlinear input
(`input_hasFDerivAt`, kernel by kernel). The complex extension is the reading here.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Lemma 32, p. 24)][spek2020neural]. -/
def delayedLinearization (K : ExpKernelField) (s : ℝ) : History K.h ℂ →L[ℂ] C(Site, ℂ) :=
  ∑ j, variation ℂ (K.kernelField j) s

/-- `ψ` **lies in the domain of the generator `A` of the linearized semigroup, with `A ψ = ψ'`**:
`ψ` is continuously differentiable in time as a map `[-h, 0] → C(Ω)`, with derivative `ψ'`
(one-sided at the ends of `[-h, 0]`); its present profile `q = ψ(0)` lies in `D(B)`, that is, it
is the restriction of a twice continuously differentiable `Q` with `Q'(±1) = 0`; and
`ψ'(0) = B ψ(0) + DG(0) ψ` with `B q = d q'' - α q`. This is the source's description of `A`, for
positive diffusion. The encoding of `C¹` by the derivative of the extension of `ψ`, and of
`C²(Ω)` by restrictions of twice continuously differentiable functions on `ℝ`, is the reading
here.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Theorem 25, p. 17, and Section 3, p. 24)][spek2020neural]. -/
def IsLinearizedGeneratorPair (K : ExpKernelField) (s : ℝ) (ψ ψ' : History K.h ℂ) : Prop :=
  (∀ θ : Icc (-K.h) 0, HasDerivWithinAt (IccExtend K.neg_h_nonpos ψ.curry) (ψ'.curry θ)
    (Icc (-K.h) 0) θ) ∧
  ∃ Q : ℝ → ℂ, ContDiff ℝ 2 Q ∧ deriv Q (-1) = 0 ∧ deriv Q 1 = 0 ∧
    (∀ x : Site, ψ (K.presentTime, x) = Q x) ∧
    ∀ x : Site, ψ' (K.presentTime, x) =
      K.d * deriv (deriv Q) x - K.α * Q x + delayedLinearization K s ψ x

/-- `ψ` is an **eigenvector of the generator `A` for the eigenvalue `z`**: a nonzero history in
the domain of `A` with `A ψ = z ψ`. So `z` lies in the point spectrum `σ_p(A)` when such a `ψ`
exists.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Theorem 28, p. 19)][spek2020neural]. -/
def IsGeneratorEigenpair (K : ExpKernelField) (s : ℝ) (z : ℂ) (ψ : History K.h ℂ) : Prop :=
  ψ ≠ 0 ∧ IsLinearizedGeneratorPair K s ψ (z • ψ)

/-- The **characteristic operator `Δ(z) = z - B - K_z`** applied to a continuous profile `q`, at a
site `x`: `z q(x) - (d q''(x) - α q(x)) - Σⱼ Kⱼ^z q (x)`, where `K_z q = DG(0)(e^{z θ} q)`. The
derivatives are those of `q` on `ℝ`; the operator means `Δ(z)` on `D(B)` for a twice continuously
differentiable `q`.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Theorem 28, (31), p. 19, and (CE) and (49), pp. 24–25)][spek2020neural]. -/
def characteristicResidual (K : ExpKernelField) (s : ℝ) (z : ℂ) (q : ℝ → ℂ) (hq : Continuous q)
    (x : Site) : ℂ :=
  z * q x - (K.d * deriv (deriv q) x - K.α * q x) -
    ∑ j, variation ℂ (K.kernelField j) s (modeHistory (K.kernelField j) z q hq) x

/-- The **shifted decay `kⱼ(z) = μⱼ + z`** of the `j`-th kernel.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((49), p. 25)][spek2020neural]. -/
def kernelRate (K : ExpKernelField) (j : Fin K.n) (z : ℂ) : ℂ := K.μ j + z

/-- The **coefficient `cⱼ(z) = S'(0) α ηⱼ e^{-τ₀ z}`** of the `j`-th kernel, for a firing law of
slope `s = S'(0)` at zero.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((49), p. 25)][spek2020neural]. -/
def kernelCoeff (K : ExpKernelField) (s : ℝ) (j : Fin K.n) (z : ℂ) : ℂ :=
  ((K.α * s * K.η j : ℝ) : ℂ) * Complex.exp (-K.offset * z)

/-- The **characteristic polynomial**
`P_z(ρ) = (α + z - d ρ²) Πₚ (kₚ(z)² - ρ²) - 2 Σⱼ cⱼ(z) kⱼ(z) Π_{p ≠ j} (kₚ(z)² - ρ²)`, evaluated
at `ρ`: the polynomial of the exponential solutions `e^{ρ x}` of the differential equation the
characteristic equation implies.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((50), p. 26)][spek2020neural]. -/
def characteristicPolynomial (K : ExpKernelField) (s : ℝ) (z ρ : ℂ) : ℂ :=
  (K.α + z - K.d * ρ ^ 2) * ∏ p, (kernelRate K p z ^ 2 - ρ ^ 2) -
    2 * ∑ j, kernelCoeff K s j z * kernelRate K j z *
      ∏ p ∈ Finset.univ.erase j, (kernelRate K p z ^ 2 - ρ ^ 2)

/-- The **even boundary matrix `S_{z,even}`** for roots `ρ₁, …, ρ_{n+1}`: the entry of row
`j ≤ n` and column `m` is `(kⱼ cosh ρₘ + ρₘ sinh ρₘ) / (kⱼ² - ρₘ²)`, and the last row, from the
boundary conditions, is `ρₘ sinh ρₘ`.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((56) and (58), p. 28)][spek2020neural]. -/
def evenBoundaryMatrix (K : ExpKernelField) (z : ℂ) (ρ : Fin (K.n + 1) → ℂ) :
    Matrix (Fin (K.n + 1)) (Fin (K.n + 1)) ℂ :=
  Matrix.of fun i m => Fin.lastCases (ρ m * Complex.sinh (ρ m))
    (fun j => (kernelRate K j z * Complex.cosh (ρ m) + ρ m * Complex.sinh (ρ m)) /
      (kernelRate K j z ^ 2 - ρ m ^ 2)) i

/-- The **odd boundary matrix `S_{z,odd}`** for roots `ρ₁, …, ρ_{n+1}`: the entry of row `j ≤ n`
and column `m` is `(ρₘ cosh ρₘ + kⱼ sinh ρₘ) / (kⱼ² - ρₘ²)`, and the last row, from the boundary
conditions, is `ρₘ cosh ρₘ`.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((56) and (58), p. 28)][spek2020neural]. -/
def oddBoundaryMatrix (K : ExpKernelField) (z : ℂ) (ρ : Fin (K.n + 1) → ℂ) :
    Matrix (Fin (K.n + 1)) (Fin (K.n + 1)) ℂ :=
  Matrix.of fun i m => Fin.lastCases (ρ m * Complex.cosh (ρ m))
    (fun j => (ρ m * Complex.cosh (ρ m) + kernelRate K j z * Complex.sinh (ρ m)) /
      (kernelRate K j z ^ 2 - ρ m ^ 2)) i

/-- The **hyperbolic profile** `Σₘ (aₘ cosh(ρₘ x) + bₘ sinh(ρₘ x))`, the general solution of the
differential equation of the characteristic polynomial when its roots `±ρₘ` are distinct.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
((51), p. 26)][spek2020neural]. -/
def hyperbolicProfile {N : ℕ} (ρ a b : Fin N → ℂ) (x : ℝ) : ℂ :=
  ∑ m, (a m * Complex.cosh (ρ m * x) + b m * Complex.sinh (ρ m * x))

end Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum
