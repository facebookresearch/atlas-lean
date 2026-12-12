/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Physics

open scoped BigOperators

/-- For real $a,b,A_1,A_2,\omega_1,\omega_2$, the ordered list of (frequency, signed coefficient)
pairs is $(0,b(A_1^2+A_2^2)/2)$, $(\omega_1,aA_1)$, $(\omega_2,aA_2)$, $(2\omega_1,bA_1^2/2)$,
$(2\omega_2,bA_2^2/2)$, $(\omega_1+\omega_2,bA_1A_2)$, $(|\omega_1-\omega_2|,bA_1A_2)$. Zero
coefficients and repeated frequencies are retained. -/
public noncomputable def quadraticResponseLines (a b A₁ A₂ ω₁ ω₂ : ℝ) : List (ℝ × ℝ) :=
  [(0, b * (A₁ ^ 2 + A₂ ^ 2) / 2), (ω₁, a * A₁), (ω₂, a * A₂),
    (2 * ω₁, b * A₁ ^ 2 / 2), (2 * ω₂, b * A₂ ^ 2 / 2),
    (ω₁ + ω₂, b * A₁ * A₂), (|ω₁ - ω₂|, b * A₁ * A₂)]

/-- The listed spectral lines after zero signed coefficients are removed. -/
public noncomputable def quadraticResponseSpectrum (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact (quadraticResponseLines a b A₁ A₂ ω₁ ω₂).toFinset.filter (fun p => p.2 ≠ 0)

/-- A memoryless response `y = a * x + b * x ^ 2` to a two-tone cosine input has the
explicit constant, fundamental, second-harmonic, sum-frequency and difference-frequency
coefficients below, without restrictions on its real parameters. For positive input frequencies
with all seven listed frequencies distinct, its nonzero frequency–coefficient pairs form the
unique finite cosine expansion at distinct nonnegative frequencies. In each pair the signed
coefficient is the amplitude, and its absolute value is the magnitude.

The cubic single-tone identity gives the first and third harmonics. For the general odd-response
refinement we assume a continuous real nonlinearity and a positive single-tone frequency:
continuity ensures that the Fourier coefficient integrals exist. The response is periodic and
changes sign after half a period; its DC and even cosine Fourier coefficients, and all sine
Fourier coefficients, vanish. Thus only odd cosine harmonics can have nonzero coefficients.

Feynman, Leighton and Sands use linear gain $K$ and quadratic coefficient $K\epsilon$, with
$\epsilon$ small. Their two-tone calculation gives the constant, fundamental, doubled, sum and
difference terms. The uniqueness statement for arbitrary distinct nonnegative frequencies and the
Fourier coefficient statement for every continuous odd response are further targets, not results
proved in the cited chapter.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition, Sections 50-2, 50-5 and 50-6,
https://www.feynmanlectures.caltech.edu/I_50.html. -/
public theorem_wanted quadraticResponse_harmonics (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    let x : ℝ → ℝ := fun t => A₁ * Real.cos (ω₁ * t) + A₂ * Real.cos (ω₂ * t)
    let y : ℝ → ℝ := fun t => a * x t + b * (x t) ^ 2
    let S := quadraticResponseSpectrum a b A₁ A₂ ω₁ ω₂
    (∀ t : ℝ,
      y t = b * (A₁ ^ 2 + A₂ ^ 2) / 2 +
        a * A₁ * Real.cos (ω₁ * t) + a * A₂ * Real.cos (ω₂ * t) +
        b * A₁ ^ 2 / 2 * Real.cos ((2 * ω₁) * t) +
        b * A₂ ^ 2 / 2 * Real.cos ((2 * ω₂) * t) +
        b * A₁ * A₂ * (Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t))) ∧
    (0 < ω₁ → 0 < ω₂ → ((quadraticResponseLines a b A₁ A₂ ω₁ ω₂).map Prod.fst).Nodup →
      (∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) ∧
      Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
      (∀ t : ℝ, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) ∧
      (∀ s : Finset (ℝ × ℝ),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) →
        Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) →
        (∀ t : ℝ, y t = ∑ p ∈ s, p.2 * Real.cos (p.1 * t)) → s = S)) ∧
    (∀ A ω t : ℝ,
      (A * Real.cos (ω * t)) ^ 3 =
        A ^ 3 / 4 * (3 * Real.cos (ω * t) + Real.cos ((3 * ω) * t))) ∧
    (∀ (f : ℝ → ℝ) (A ω : ℝ), Continuous f → (∀ u : ℝ, f (-u) = -f u) → 0 < ω →
      let z : ℝ → ℝ := fun t => f (A * Real.cos (ω * t))
      let T := 2 * Real.pi / ω
      Function.Periodic z T ∧
      (∀ t : ℝ, z (t + Real.pi / ω) = -z t) ∧
      (∀ n : ℕ,
        IntervalIntegrable (fun t => z t * Real.cos ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T ∧
        IntervalIntegrable (fun t => z t * Real.sin ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) = 0) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.sin ((n : ℝ) * ω * t)) = 0))

end WantedExt.Physics
