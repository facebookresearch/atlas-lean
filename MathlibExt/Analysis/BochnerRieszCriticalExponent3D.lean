/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Optimization Problem 77a: 3D critical Bochner--Riesz exponent

Source: `optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, SHA-256
`4d3b9040c85617f26f07d0b08b68a1d82afc5c936922328f166a6282c72bcf55`.

Mathlib's Fourier pair uses `exp (2 * π * I * ·)`, with a negative sign in
the forward transform and a positive sign in the inverse. The operator below
uses that paired normalization. It is dilation-equivalent to the source's
displayed `exp (I * x · ξ)` convention, so the `Lᵖ` boundedness range and
critical exponent are unchanged.

This module holds the definitions and the lower bound `3 ≤ C₇₇`, which is immediate from the
definition of `C₇₇` as an infimum of thresholds `Γ ≥ 3`. The other rows of the record are
requests in `WantedExt.Analysis.BochnerRieszCriticalExponent3DWanted`.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/-- Euclidean physical and frequency space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Complex-valued Schwartz functions on `ℝ³`. -/
abbrev Schwartz3 := SchwartzMap R3 ℂ

/-- The positive part `(1 - ‖ξ‖²)₊`. -/
noncomputable def radialCutoff (ξ : R3) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0

/-- The frequency-side Bochner--Riesz multiplier applied to a Schwartz function. -/
noncomputable def bochnerRieszMultiplier
    (order : ℝ) (f : Schwartz3) (ξ : R3) : ℂ :=
  (Real.rpow (radialCutoff ξ) order : ℝ) *
    (SchwartzMap.fourierTransformCLM ℂ f) ξ

/-- The paired inverse Fourier transform of the Bochner--Riesz multiplier. -/
noncomputable def bochnerRiesz (order : ℝ) (f : Schwartz3) : R3 → ℂ :=
  FourierTransform.fourierInv (bochnerRieszMultiplier order f)

/-- The source restriction `λ > 0`. -/
def ValidOrder (order : ℝ) : Prop :=
  0 < order

/-- `λ₃,p = max {0, 3 |1/p - 1/2| - 1/2}`, including `p = ∞`. -/
noncomputable def criticalExponent (p : ENNReal) : ℝ :=
  max 0 (3 * |(p⁻¹).toReal - (1 / 2 : ℝ)| - (1 / 2 : ℝ))

/-- The concrete multiplier has a bounded extension to Mathlib's `Lᵖ(ℝ³)`. -/
def HasBoundedExtension (p : ENNReal) (hp : 1 ≤ p) (order : ℝ) : Prop :=
  letI : Fact (1 ≤ p) := ⟨hp⟩
  ValidOrder order ∧
    ∃ extension :
        Lp ℂ p (volume : Measure R3) →L[ℂ]
          Lp ℂ p (volume : Measure R3),
      ∀ f : Schwartz3,
        ∃ multiplier_integrable : Integrable (bochnerRieszMultiplier order f),
          ∃ output_mem : MemLp (bochnerRiesz order f) p (volume : Measure R3),
            extension (f.toLp p (volume : Measure R3)) =
              output_mem.toLp (bochnerRiesz order f)

/-- The full endpoint-aware three-dimensional Bochner--Riesz conjecture. -/
def bochnerRieszConjecture : Prop :=
  ∀ (p p' : ENNReal) (hp : 1 ≤ p),
    p.HolderConjugate p' →
      ∀ order : ℝ, criticalExponent p < order →
        HasBoundedExtension p hp order

/-- A threshold `Γ` with `3 ≤ Γ` such that, for every `1 ≤ p ≤ ∞` with Hölder conjugate `p'` and
`Γ ≤ max p p'`, and every order above `criticalExponent p`, the Bochner--Riesz multiplier of that
order has a bounded extension to `Lᵖ(ℝ³)` (`HasBoundedExtension`). -/
def AdmissibleGamma (Γ : ENNReal) : Prop :=
  3 ≤ Γ ∧
    ∀ (p p' : ENNReal) (hp : 1 ≤ p),
      p.HolderConjugate p' →
        Γ ≤ max p p' →
          ∀ order : ℝ, criticalExponent p < order →
            HasBoundedExtension p hp order

/-- Admissible symmetric thresholds. -/
def admissibleGammas : Set ENNReal :=
  {Γ | AdmissibleGamma Γ}

/-- `C₇₇`, the infimum of all admissible thresholds `Γ ≥ 3`. -/
noncomputable def C77 : ENNReal :=
  sInf admissibleGammas

/-- The conjectured exact value. -/
def conjecturalValue : Prop :=
  C77 = 3

/-- The lower bound immediate from the threshold definition. -/
def establishedLowerBound : Prop :=
  3 ≤ C77

/-- Tomas's classical `TT*` upper row. -/
def historicalUpperBoundFive : Prop :=
  C77 ≤ 5

/-- Lee's previous best upper row. -/
def historicalUpperBoundTenThirds : Prop :=
  C77 ≤ (10 : ENNReal) / 3

/-- Wu's current upper row, later recovered by a different argument. -/
def currentUpperBoundThirteenFourths : Prop :=
  C77 ≤ (13 : ENNReal) / 4

/-- The frozen source's best established range. -/
def bestEstablishedRange : Prop :=
  (3 : ENNReal) ≤ C77 ∧ C77 ≤ 13 / 4

/--
The lower bound `3 ≤ C77` (`establishedLowerBound`).

Optimization Problems record 77a lists `3` as the lower bound, immediate from the definition of
`C₇₇` as an infimum over thresholds `Γ ≥ 3`, and conjectured to be sharp.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of lower bounds, citing S. Wu, On the
Bochner–Riesz operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Conjecture 1.1).
-/
theorem establishedLowerBound_holds : establishedLowerBound :=
  le_sInf fun _ hΓ => hΓ.1

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
