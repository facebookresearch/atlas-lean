/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Brennan's integrability problem: definitions and the exponent `2`

Definitions for Brennan's conjecture on the integrability of the derivative of a conformal map
onto the unit disk, and for Brennan's exponent `C₆₇` of Optimization Problems record 67a.

The derivative of a conformal map `phi` of a domain `Omega` onto the unit disk is square
integrable, with `∫_Omega |phi'|² dA = π` (`conformalDerivativeSquareIntegral_holds`): the
Jacobian determinant of `phi`, viewed as a map of `ℝ²`, is `|phi'|²`, so the change of
variables formula turns the integral into the area of the disk. Hence `2 ≤ C₆₇`
(`trivialLowerBound_holds`). The other rows of the record are requests in
`WantedExt.Analysis.BrennanIntegrabilityWanted`.
-/

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The boundary of `Omega` in the one-point compactification of the complex
plane, so a boundary point at infinity is retained. -/
def extendedBoundary (Omega : Set ℂ) : Set (OnePoint ℂ) :=
  frontier ((fun z : ℂ => (z : OnePoint ℂ)) '' Omega)

/-- The domain is open and simply connected, with at least two distinct boundary points in the
extended complex plane. -/
def AdmissibleDomain (Omega : Set ℂ) : Prop :=
  IsOpen Omega ∧ IsSimplyConnected Omega ∧
    ∃ a ∈ extendedBoundary Omega, ∃ b ∈ extendedBoundary Omega, a ≠ b

/-- A holomorphic conformal bijection from an open, simply connected `Omega ⊆ ℂ` with at least two
distinct boundary points in the extended complex plane (`AdmissibleDomain`) onto the open unit disk.
The global function is constrained only on `Omega`. -/
def IsConformalEquivToUnitDisk (Omega : Set ℂ) (phi : ℂ → ℂ) : Prop :=
  AdmissibleDomain Omega ∧
    BijOn phi Omega (ball 0 1) ∧
    ∀ z ∈ Omega, DifferentiableAt ℂ phi z ∧ deriv phi z ≠ 0

/-- The area integral `∫_Omega |phi'(z)|^p dA(z)`. -/
def derivativePowerIntegral (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Omega, ENNReal.ofReal (Real.rpow ‖deriv phi z‖ p) ∂volume

/-- Finiteness of the derivative-power area integral. -/
def DerivativeIntegrable (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : Prop :=
  derivativePowerIntegral Omega phi p < ∞

/-- Integrability at `p` for every open, simply connected `Omega ⊆ ℂ` with at least two distinct
boundary points in the extended complex plane and every conformal map of `Omega` onto the open unit
disk. -/
def UniversalIntegrability (p : ℝ) : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi → DerivativeIntegrable Omega phi p

/-- Brennan's conjecture: for every `p` with `4 / 3 < p < 4`, the derivative of every conformal map
from an open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane onto the open unit disk is `p`-integrable over `Omega`
(`UniversalIntegrability p`). -/
def conjecture : Prop :=
  ∀ p : ℝ, 4 / 3 < p → p < 4 → UniversalIntegrability p

/-- Real exponents satisfying universal integrability, embedded in the
extended real line before taking a supremum. -/
def admissibleExponentSet : Set EReal :=
  (fun p : ℝ => (p : EReal)) '' {p | UniversalIntegrability p}

/-- Brennan's exponent `B_Bre`, the supremum of universally admissible real
exponents in the complete lattice `EReal`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def B_Bre : EReal :=
  sSup admissibleExponentSet

/-- Optimization Problems constant (not read; unverified): `C67 := B_Bre`. -/
def C67 : EReal :=
  B_Bre

/-- The source-reported historical Brennan range (not read; unverified): for some `p0 > 3`, every
exponent strictly between `4/3` and `p0` is universally integrable. -/
def brennanHistoricalRange : Prop :=
  ∃ p0 : ℝ, 3 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The source-reported historical Brennan lower bound `B_Bre > 3` (not read; unverified). -/
def brennanHistoricalLowerBound : Prop :=
  B_Bre > (3 : EReal)

/-- A range of universal integrability `4 / 3 < p < p0` for some `p0 > 1711 / 500`.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalRange : Prop :=
  ∃ p0 : ℝ, 1711 / 500 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The lower bound `B_Bre > 1711 / 500`, the decimal `3.422` written exactly.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalLowerBound : Prop :=
  B_Bre > ((1711 / 500 : ℝ) : EReal)

/-- The endpoint equality `B_Bre = 4`. -/
def conjecturalEndpointEquality : Prop :=
  B_Bre = (4 : EReal)

/-- The change-of-variables identity behind the source's trivial `p = 2` row (not read; unverified):
for every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane and every conformal map `phi` of `Omega` onto the open unit disk
(`IsConformalEquivToUnitDisk`), the derivative-square area integral over `Omega` equals the area
`pi` of the disk. -/
def conformalDerivativeSquareIntegral : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi →
      derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi

/-- The table's trivial lower bound `2 ≤ C67` (not read; unverified). -/
def trivialLowerBound : Prop :=
  (2 : EReal) ≤ C67

/-- The source's non-strict upper bound `C67 ≤ 4` (not read; unverified). -/
def upperBoundFour : Prop :=
  C67 ≤ (4 : EReal)

end

/-- The real Jacobian determinant of multiplication by a complex number `d` is `‖d‖²`. -/
private theorem det_restrictScalars_toSpanSingleton (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ d : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) =
      d • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
    pow_one, mul_one, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/--
The statement that, for every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary
points in the extended complex plane and every conformal map `phi` of `Omega` onto the unit disk,
`derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi`
(`conformalDerivativeSquareIntegral`).
-/
theorem conformalDerivativeSquareIntegral_holds : conformalDerivativeSquareIntegral := by
  intro Omega phi h
  obtain ⟨⟨hOpen, -, -⟩, hbij, hdiff⟩ := h
  have hderiv : ∀ x ∈ Omega, HasFDerivWithinAt phi
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv phi x)).restrictScalars ℝ) Omega x :=
    fun x hx => ((hdiff x hx).1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have key := lintegral_abs_det_fderiv_eq_addHaar_image volume hOpen.measurableSet hderiv
    hbij.injOn
  rw [hbij.image_eq, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi] at key
  rw [derivativePowerIntegral, ← key]
  congr 1
  funext z
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (sq_nonneg _), Real.rpow_eq_pow,
    Real.rpow_two]

/--
The statement that `2 ≤ C67`, a lower bound (`trivialLowerBound`).
-/
theorem trivialLowerBound_holds : trivialLowerBound := by
  refine le_sSup ⟨2, fun Omega phi h => ?_, by norm_cast⟩
  rw [DerivativeIntegrable, conformalDerivativeSquareIntegral_holds Omega phi h]
  exact ENNReal.ofReal_lt_top

end MathlibExt.Analysis.BrennanIntegrabilityWanted
