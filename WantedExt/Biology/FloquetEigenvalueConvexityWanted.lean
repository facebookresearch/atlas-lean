/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Convexity and averaged comparisons for the renewal Floquet eigenvalue -/

@[expose] public section

namespace WantedExt.Biology.FloquetEigenvalueConvexityWanted

open MeasureTheory

/-- Death and renewal rates; the birth indices are source phase, then target phase. -/
structure Coefficients (I : ℕ) where
  death : Fin I → ℝ → ℝ → ℝ
  birth : Fin I → Fin I → ℝ → ℝ → ℝ

/-- Nonnegative rates, periodic in time, with all age conditions restricted to `[0, ∞)`. -/
def IsPeriodicNonnegative {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (∀ i x, 0 ≤ x →
    (∀ t, 0 ≤ c.death i t x) ∧ Function.Periodic (fun t => c.death i t x) T) ∧
  (∀ j i x, 0 ≤ x →
    (∀ t, 0 ≤ c.birth j i t x) ∧ Function.Periodic (fun t => c.birth j i t x) T)

/-- `φ` is a positive periodic classical adjoint sub-eigenfunction at level `μ`: for each phase
`i`, `(t, x) ↦ φ i t x` is continuously differentiable on `ℝ × [0, ∞)` and `T`-periodic in
`t` at each age `x ≥ 0`, and for all `t` and `x ≥ 0` it is positive, differentiable in `t`,
differentiable in `x` within `[0, ∞)`, and satisfies
`-∂ₜ φ i t x - ∂ₓ φ i t x + (c.death i t x + μ) * φ i t x ≥ ∑ j, c.birth i j t x * φ j t 0`,
the age derivative taken within `[0, ∞)`. -/
def IsAdjointSubeigenfunction {I : ℕ} (T : ℝ) (c : Coefficients I) (μ : ℝ)
    (φ : Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φ i p.1 p.2)
    (Set.univ ×ˢ Set.Ici 0)) ∧
  (∀ i x, 0 ≤ x → Function.Periodic (fun t => φ i t x) T) ∧
  ∀ i t x, 0 ≤ x →
    0 < φ i t x ∧
    DifferentiableAt ℝ (fun s => φ i s x) t ∧
    DifferentiableWithinAt ℝ (φ i t) (Set.Ici 0) x ∧
    -deriv (fun s => φ i s x) t - derivWithin (φ i t) (Set.Ici 0) x +
      (c.death i t x + μ) * φ i t x ≥
        ∑ j : Fin I, c.birth i j t x * φ j t 0

/-- The levels `μ` for which `IsAdjointSubeigenfunction T c μ φ` holds for some `φ`:
the admissible levels of the periodic Collatz–Wielandt characterization. -/
def floquetLevels {I : ℕ} (T : ℝ) (c : Coefficients I) : Set ℝ :=
  {μ | ∃ φ, IsAdjointSubeigenfunction T c μ φ}

/-- The level set has a finite real infimum, rather than an empty or unbounded-below value. -/
def FiniteFloquetValue {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (floquetLevels T c).Nonempty ∧ BddBelow (floquetLevels T c)

/-- The Floquet value: the infimum `sInf (floquetLevels T c)` of the admissible levels, with no
periodic eigenelements assumed. Lean's `sInf` is `0` when the level set is empty or unbounded
below, so this is a finite growth value only under `FiniteFloquetValue T c`. -/
noncomputable def floquetEigenvalue {I : ℕ} (T : ℝ) (c : Coefficients I) : ℝ :=
  sInf (floquetLevels T c)

/-- Stationary adjoint levels of an autonomous system, with the rates read at time zero: the
`μ` for which some `ψ`, each `ψ i` continuously differentiable on `[0, ∞)`, is positive and
differentiable within `[0, ∞)` at every `x ≥ 0` and satisfies
`-∂ₓ ψ i x + (c.death i 0 x + μ) * ψ i x ≥ ∑ j, c.birth i j 0 x * ψ j 0`,
the derivative taken within `[0, ∞)`. -/
def perronLevels {I : ℕ} (c : Coefficients I) : Set ℝ :=
  {μ | ∃ ψ : Fin I → ℝ → ℝ,
    (∀ i, ContDiffOn ℝ 1 (ψ i) (Set.Ici 0)) ∧
    ∀ i x, 0 ≤ x →
      0 < ψ i x ∧ DifferentiableWithinAt ℝ (ψ i) (Set.Ici 0) x ∧
      -derivWithin (ψ i) (Set.Ici 0) x + (c.death i 0 x + μ) * ψ i x ≥
        ∑ j : Fin I, c.birth i j 0 x * ψ j 0}

/-- The stationary level set `perronLevels c` is nonempty and bounded below, so its infimum
is a finite real number. -/
def FinitePerronValue {I : ℕ} (c : Coefficients I) : Prop :=
  (perronLevels c).Nonempty ∧ BddBelow (perronLevels c)

/-- The Perron value of an autonomous renewal system: the infimum `sInf (perronLevels c)`.
Lean's `sInf` is `0` when the level set is empty or unbounded below, so this is a finite growth
value only under `FinitePerronValue c`. -/
noncomputable def perronEigenvalue {I : ℕ} (c : Coefficients I) : ℝ :=
  sInf (perronLevels c)

/-- Arithmetic interpolation of deaths and geometric interpolation of births.
`Real.rpow` gives `0 ^ 0 = 1`, so the endpoints recover the original nonnegative rates. -/
noncomputable def interpolate {I : ℕ} (θ : ℝ) (c₁ c₂ : Coefficients I) : Coefficients I where
  death i t x := θ * c₁.death i t x + (1 - θ) * c₂.death i t x
  birth j i t x := Real.rpow (c₁.birth j i t x) θ *
    Real.rpow (c₂.birth j i t x) (1 - θ)

/-- Arithmetic time mean over one period. -/
noncomputable def arithmeticMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Icc 0 T, f t) / T

/-- Geometric time mean with the extended-log convention: zero when `f` vanishes on a set of
positive measure in `[0, T]`, or when the negative logarithm has divergent integral. For
nonnegative integrable rates the positive logarithm is integrable, so the remaining branch is
exactly `exp(mean log)`. -/
noncomputable def geometricMean (T : ℝ) (f : ℝ → ℝ) : ℝ := by
  classical
  exact if (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), 0 < f t) ∧
      IntegrableOn (fun t => Real.log (f t)) (Set.Icc 0 T) then
    Real.exp (arithmeticMean T (fun t => Real.log (f t)))
  else 0

/-- Integrability of the coefficients over a period, separately at each nonnegative age. -/
def TimeIntegrable {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (∀ i x, 0 ≤ x → IntegrableOn (fun t => c.death i t x) (Set.Icc 0 T)) ∧
  (∀ j i x, 0 ≤ x → IntegrableOn (fun t => c.birth j i t x) (Set.Icc 0 T))

/-- Autonomous coefficients with arithmetic mean deaths and geometric mean births. -/
noncomputable def geometricTimeAverage {I : ℕ} (T : ℝ) (c : Coefficients I) :
    Coefficients I where
  death i _ x := arithmeticMean T (fun t => c.death i t x)
  birth j i _ x := geometricMean T (fun t => c.birth j i t x)

/-- Autonomous coefficients with arithmetic means for both kinds of rate. -/
noncomputable def arithmeticTimeAverage {I : ℕ} (T : ℝ) (c : Coefficients I) :
    Coefficients I where
  death i _ x := arithmeticMean T (fun t => c.death i t x)
  birth j i _ x := arithmeticMean T (fun t => c.birth j i t x)

/-- The renewal Floquet eigenvalue is convex in death rates and geometrically convex in birth
rates: for `θ ∈ [0, 1]`, the rates `θ d₁ + (1 - θ) d₂` and `B₁ ^ θ * B₂ ^ (1 - θ)` have
growth value at most `θ λ₁ + (1 - θ) λ₂`. The model has finitely many nonempty phases and
nonnegative ages, with nonnegative time-periodic coefficients in
`∂ₜ nᵢ + ∂ₓ nᵢ + dᵢ nᵢ = 0`,
`nᵢ(t, 0) = ∑ⱼ ∫₀^∞ Bⱼ→ᵢ(t, x) nⱼ(t, x) dx`.

The second clause gives `λg ≤ λF` for arithmetic time-averaged deaths and geometric
time-averaged births. The third gives `λP ≤ λF` for the arithmetic time-averaged system
when births are time-independent: periodic modulation of deaths cannot lower growth at
fixed mean. These averaged comparisons explicitly require time-integrable coefficients.
Zero births are allowed: interpolation uses `0 ^ 0 = 1`, and the geometric time mean
is zero if births vanish on a set of positive measure or their logarithm has integral `-∞`.

The differential inequalities are interpreted classically, with continuously differentiable
adjoints on the nonnegative-age domain.
Floquet values use the source's relaxed definition of the Floquet eigenvalue,
inspired by the Collatz–Wielandt characterization (Appendix A, (7), written there for a single
renewal equation): the infimum of the levels admitting a positive periodic dual
sub-eigenfunction, without assuming existence of eigenelements. Autonomous Perron values are
defined here in the same way, with time-independent adjoints. All
level sets used in a comparison are assumed nonempty and bounded below, so their real infima
represent finite growth values.

Source: Jean Clairambault, Stéphane Gaubert and Thomas Lepoutre,
"Circadian rhythm and cell population growth", arXiv:1006.3459 (2010),
Section 3.2, Theorem 1 in Section 3.3, and Appendix A, "Proof of the convexity result",
https://doi.org/10.48550/arXiv.1006.3459. -/
public theorem_wanted floquet_eigenvalue_convex_and_averaged
    (I : ℕ) (hI : 0 < I) (T : ℝ) (hT : 0 < T) :
    (∀ (c₁ c₂ : Coefficients I)
      (hRates₁ : IsPeriodicNonnegative T c₁) (hRates₂ : IsPeriodicNonnegative T c₂)
      (hFinite₁ : FiniteFloquetValue T c₁) (hFinite₂ : FiniteFloquetValue T c₂)
      (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1)
      (hFiniteθ : FiniteFloquetValue T (interpolate θ c₁ c₂)),
      floquetEigenvalue T (interpolate θ c₁ c₂) ≤
        θ * floquetEigenvalue T c₁ + (1 - θ) * floquetEigenvalue T c₂) ∧
    (∀ (c : Coefficients I) (hRates : IsPeriodicNonnegative T c)
      (hIntegrable : TimeIntegrable T c) (hFinite : FiniteFloquetValue T c)
      (hFiniteG : FinitePerronValue (geometricTimeAverage T c)),
      perronEigenvalue (geometricTimeAverage T c) ≤ floquetEigenvalue T c) ∧
    (∀ (c : Coefficients I) (hRates : IsPeriodicNonnegative T c)
      (hIntegrable : TimeIntegrable T c) (hFinite : FiniteFloquetValue T c)
      (hBirth : ∀ (j i : Fin I) (t x : ℝ), 0 ≤ x → c.birth j i t x = c.birth j i 0 x)
      (hFiniteP : FinitePerronValue (arithmeticTimeAverage T c)),
      perronEigenvalue (arithmeticTimeAverage T c) ≤ floquetEigenvalue T c)

/-- Death rates shifted in time by `φ`, birth rates unchanged: `dᵢ(t + φ, x)` and
`Bⱼ→ᵢ(t, x)`, the rates when a periodic drug schedule that acts only on deaths starts at
phase `φ`.

Source: Jean Clairambault, Stéphane Gaubert and Thomas Lepoutre,
"Circadian rhythm and cell population growth", arXiv:1006.3459 (2010), Section 3.4,
https://doi.org/10.48550/arXiv.1006.3459. -/
def shiftDeath {I : ℕ} (φ : ℝ) (c : Coefficients I) : Coefficients I where
  death i t x := c.death i (t + φ) x
  birth := c.birth

/-- Arithmetic time mean of the death rates over one period, birth rates unchanged:
`T⁻¹ ∫₀^T dᵢ(t, x) dt` and `Bⱼ→ᵢ(t, x)`, the rates when the same dose per period of a drug
that acts only on deaths is given by constant infusion. The mean is read as `0` when
`dᵢ(·, x)` is not integrable on `[0, T]`.

Source: Jean Clairambault, Stéphane Gaubert and Thomas Lepoutre,
"Circadian rhythm and cell population growth", arXiv:1006.3459 (2010), Section 3.4,
https://doi.org/10.48550/arXiv.1006.3459. -/
noncomputable def deathTimeAverage {I : ℕ} (T : ℝ) (c : Coefficients I) : Coefficients I where
  death i _ x := arithmeticMean T (fun t => c.death i t x)
  birth := c.birth

/-- Phase-averaged chronotherapy inequality: constant infusion has at most the phase average
of the growth values of the periodic schedules with the same dose. The model has finitely
many phases and nonnegative ages, with nonnegative coefficients of period `T > 0` in time, in
`∂ₜ nᵢ + ∂ₓ nᵢ + dᵢ nᵢ = 0`,
`nᵢ(t, 0) = ∑ⱼ ∫₀^∞ Bⱼ→ᵢ(t, x) nⱼ(t, x) dx`,
whose death rates are integrable over a period at each age. Write `λ(φ)` for the Floquet
value of the rates with deaths `dᵢ(t + φ, x)` and `λu` for that of the rates with deaths
`T⁻¹ ∫₀^T dᵢ(t, x) dt`; both keep the births `Bⱼ→ᵢ(t, x)`. If the level sets of these values
are nonempty and bounded below for every phase `φ ∈ [0, T)` and for the averaged rates, and
`φ ↦ λ(φ)` is integrable on `[0, T]`, then:

1. `λu ≤ T⁻¹ ∫₀^T λ(φ) dφ`;
2. some phase `φ ∈ [0, T)` has `λu ≤ λ(φ)`;
3. if the phases `φ ∈ [0, T)` with `λ(φ) < λu` form a set of positive Lebesgue measure, so do
   those with `λu < λ(φ)`.

Floquet values follow the source's relaxed definition: the infimum of the levels that admit
a positive periodic classical adjoint sub-eigenfunction. The source states the third clause for
single phases; it does not prove it for sets of positive measure.

Source: Jean Clairambault, Stéphane Gaubert and Thomas Lepoutre,
"Circadian rhythm and cell population growth", arXiv:1006.3459 (2010), Section 3.4,
"An argument in favor of the indirect influence of the circadian control on tumour cells",
a consequence of Theorem 1, https://doi.org/10.48550/arXiv.1006.3459. -/
public theorem_wanted floquetEigenvalue_deathTimeAverage_le_phase_average
    {I : ℕ} (T : ℝ) (hT : 0 < T) (c : Coefficients I)
    (hRates : IsPeriodicNonnegative T c)
    (hDeathIntegrable :
      ∀ i x, 0 ≤ x → IntegrableOn (fun t => c.death i t x) (Set.Icc 0 T))
    (hFiniteShift : ∀ φ ∈ Set.Ico 0 T, FiniteFloquetValue T (shiftDeath φ c))
    (hFiniteAverage : FiniteFloquetValue T (deathTimeAverage T c))
    (hPhaseIntegrable :
      IntegrableOn (fun φ => floquetEigenvalue T (shiftDeath φ c)) (Set.Icc 0 T)) :
    floquetEigenvalue T (deathTimeAverage T c) ≤
        arithmeticMean T (fun φ => floquetEigenvalue T (shiftDeath φ c)) ∧
      (∃ φ ∈ Set.Ico 0 T,
        floquetEigenvalue T (deathTimeAverage T c) ≤ floquetEigenvalue T (shiftDeath φ c)) ∧
      (volume {φ ∈ Set.Ico 0 T |
          floquetEigenvalue T (shiftDeath φ c) < floquetEigenvalue T (deathTimeAverage T c)} ≠ 0 →
        volume {φ ∈ Set.Ico 0 T |
          floquetEigenvalue T (deathTimeAverage T c) < floquetEigenvalue T (shiftDeath φ c)} ≠ 0)

end WantedExt.Biology.FloquetEigenvalueConvexityWanted
