/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous approximation of death-birth fixation probabilities on the star graph

The star graph on `N` vertices joins its centre to each of its `N - 1` leaves. Residents `A` and
mutants `B` live on its vertices, and under weak selection the birth and death fitnesses of `B`
relative to `A` are `φ₁(x) = 1 + ψ₁(x) / N` and `φ₂(x) = 1 + ψ₂(x) / N`, where `x` is the fraction
of mutant leaves and `ψ₁, ψ₂ ∈ C^∞([0, 1], ℝ)` may be frequency dependent. In the death-birth
process a vertex is chosen to die with probability proportional to its death fitness, and one of
its neighbours, chosen with probability proportional to birth fitness, places an offspring there.
Writing `z = 1 / N`, the state of the process is the type of the individual at the centre together
with the fraction `x ∈ {0, z, 2z, …, 1 - z}` of mutant leaves. For `i < N`, `p₁ i` and `p₂ i` are
the probabilities that `B` fixes from `i` mutant leaves and a mutant, respectively resident,
centre. One-step analysis of the jump chain conditioned on moving to another state gives the `2N`
linear equations `IsFixationVector`, whose coefficients are `coeffA`, `coeffB`, `coeffC` and
`coeffD`.

Taylor expanding those equations in `z` gives a first-order system, solved by `leadingMutant` and
`leadingResident`, and a second-order corrector system, solved by `correctorMutant` and
`correctorResident`; `candidateMutant` and `candidateResident` are the resulting approximations
`f₁ + z g₁` and `f₂ + z g₂` of the two families of fixation probabilities.

## Main statements

* `exists_abs_fixation_sub_candidate_le`: **Theorem 1 of da Silva and Souza.** For smooth `ψ₁`
  and `ψ₂` there is a constant `C`, independent of `N`, such that for every `N` the fixation
  vector of the death-birth process on the star graph with `N` vertices and the candidate vector
  differ by at most `C / N` in every entry, that is, by at most `C / N` in the supremum norm.

## References

* Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation probability of
  the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026), 11,
  <https://doi.org/10.1007/s00285-025-02309-7>; preprint arXiv:2209.04572v2, Section 2.2
  (equations (1) and (3)), Section 3.1 (equations (5)–(7), the quadrature formulas for `g₁` and
  `g₂`, and Theorem 1) and Appendix A (Proposition 2),
  <https://doi.org/10.48550/arXiv.2209.04572>.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.StarGraphDeathBirthApproximationWanted

open Set
open scoped ContDiff

noncomputable section

/-- The coefficient `a_x(z) = z (1 + z ψ₂(x + z)) / (1 + x z ψ₁(x + z) + z² ψ₂(x + z))` of the
death-birth jump chain on the star graph: the probability that, from a mutant centre and a
fraction `x` of mutant leaves, the next change of state replaces the centre by the offspring of a
resident leaf, leaving the leaves unchanged.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 2.2, equation (3). -/
def coeffA (ψ₁ ψ₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  z * (1 + z * ψ₂ (x + z)) / (1 + x * z * ψ₁ (x + z) + z ^ 2 * ψ₂ (x + z))

/-- The coefficient `b_x(z) = (1 - z + x z ψ₁(x + z)) / (1 + x z ψ₁(x + z) + z² ψ₂(x + z))` of the
death-birth jump chain on the star graph: the probability that, from a mutant centre and a
fraction `x` of mutant leaves, the next change of state replaces a resident leaf by the offspring
of the centre, so that the fraction of mutant leaves becomes `x + z`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 2.2, equation (3). -/
def coeffB (ψ₁ ψ₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (1 - z + x * z * ψ₁ (x + z)) / (1 + x * z * ψ₁ (x + z) + z ^ 2 * ψ₂ (x + z))

/-- The coefficient
`c_x(z) = (1 + z ψ₂(x))(1 - z + x z ψ₁(x)) / ((1 + z ψ₂(x))(1 - z + x z ψ₁(x)) + z (1 + z ψ₁(x)))`
of the death-birth jump chain on the star graph: the probability that, from a resident centre and
a fraction `x` of mutant leaves, the next change of state replaces a mutant leaf by the offspring
of the centre, so that the fraction of mutant leaves becomes `x - z`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 2.2, equation (3). -/
def coeffC (ψ₁ ψ₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (1 + z * ψ₂ x) * (1 - z + x * z * ψ₁ x) /
    ((1 + z * ψ₂ x) * (1 - z + x * z * ψ₁ x) + z * (1 + z * ψ₁ x))

/-- The coefficient
`d_x(z) = z (1 + z ψ₁(x)) / ((1 + z ψ₂(x))(1 - z + x z ψ₁(x)) + z (1 + z ψ₁(x)))` of the
death-birth jump chain on the star graph: the probability that, from a resident centre and a
fraction `x` of mutant leaves, the next change of state replaces the centre by the offspring of a
mutant leaf, leaving the leaves unchanged.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 2.2, equation (3). -/
def coeffD (ψ₁ ψ₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  z * (1 + z * ψ₁ x) / ((1 + z * ψ₂ x) * (1 - z + x * z * ψ₁ x) + z * (1 + z * ψ₁ x))

/-- The fixation vector of the death-birth process on the star graph with `N` vertices, with
`z = 1 / N`: for `i < N`, `p₁ i` is the probability that the mutants fix from a mutant centre and
`i` mutant leaves and `p₂ i` the probability that they fix from a resident centre and `i` mutant
leaves. These are the probabilities `p^N_{1,x}` and `p^N_{2,x}` at `x = i z` of the source, which
characterises them as the unique pair of families with values in `[0, 1]` satisfying the one-step
equations `p₁ x = a_x(z) p₂ x + b_x(z) p₁ (x + z)` for `x = i z` with `i + 1 < N`,
`p₂ (x + z) = c_{x+z}(z) p₂ x + d_{x+z}(z) p₁ (x + z)` for `x = i z` with `i + 1 < N`, and the
boundary conditions `p₂ 0 = 0` and `p₁ (1 - z) = 1`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 2.2, equation (1), and Appendix A, Proposition 2. -/
def IsFixationVector (ψ₁ ψ₂ : ℝ → ℝ) (N : ℕ) (p₁ p₂ : ℕ → ℝ) : Prop :=
  p₂ 0 = 0 ∧ p₁ (N - 1) = 1 ∧
    (∀ i < N, p₁ i ∈ Icc (0 : ℝ) 1 ∧ p₂ i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, i + 1 < N →
      p₁ i = coeffA ψ₁ ψ₂ ((i : ℝ) / N) ((N : ℝ)⁻¹) * p₂ i +
        coeffB ψ₁ ψ₂ ((i : ℝ) / N) ((N : ℝ)⁻¹) * p₁ (i + 1)) ∧
    ∀ i, i + 1 < N →
      p₂ (i + 1) = coeffC ψ₁ ψ₂ (((i : ℝ) + 1) / N) ((N : ℝ)⁻¹) * p₂ i +
        coeffD ψ₁ ψ₂ (((i : ℝ) + 1) / N) ((N : ℝ)⁻¹) * p₁ (i + 1)

/-- The leading term `f₁(x) = (x + 1) / (2 - z)` for a mutant centre: with `f₂`, the solution of
the first-order system `f₂ - f₁ + f₁' = 0`, `f₁ - f₂ - f₂' = 0` with `f₁(1 - z) = 1` and
`f₂(0) = 0`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, equations (5) and (6). -/
def leadingMutant (z x : ℝ) : ℝ := (x + 1) / (2 - z)

/-- The leading term `f₂(x) = x / (2 - z)` for a resident centre: with `f₁`, the solution of the
first-order system `f₂ - f₁ + f₁' = 0`, `f₁ - f₂ - f₂' = 0` with `f₁(1 - z) = 1` and `f₂(0) = 0`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, equations (5) and (6). -/
def leadingResident (z x : ℝ) : ℝ := x / (2 - z)

/-- The integrand `1 + ψ₁(k) - (1 + 2k) ψ₂(k)` of the quadrature formulas for the correctors `g₁`
and `g₂`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, the quadrature formulas for `g₁` and `g₂`. -/
def correctorKernelU (ψ₁ ψ₂ : ℝ → ℝ) (k : ℝ) : ℝ := 1 + ψ₁ k - (1 + 2 * k) * ψ₂ k

/-- The integrand `1 + (1 - 2k) ψ₂(k)` of the quadrature formulas for the correctors `g₁` and
`g₂`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, the quadrature formulas for `g₁` and `g₂`. -/
def correctorKernelV (ψ₂ : ℝ → ℝ) (k : ℝ) : ℝ := 1 + (1 - 2 * k) * ψ₂ k

/-- The corrector `g₁` for a mutant centre, as the source's quadrature gives it:
`g₁(x) = ((1 + x)(1 - z) / (2 - z)²) ∫₀^{1-z} u - (x / (2 - z)) ∫₀^x u
- ((1 + x) / (2 - z)) ∫_x^{1-z} v`, with `u = correctorKernelU` and `v = correctorKernelV`. With
`g₂` it solves the second-order system `g₂ + g₁' - g₁ = (1 - x ψ₁(x) + ψ₂(x)) / (2 - z)`,
`g₁ - g₂' - g₂ = ((x - 1) ψ₁(x) + ψ₂(x) - 1) / (2 - z)` with `g₁(1 - z) = 0` and `g₂(0) = 0`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, equation (7) and the quadrature formula for
`g₁`. -/
def correctorMutant (ψ₁ ψ₂ : ℝ → ℝ) (z x : ℝ) : ℝ :=
  (1 + x) * (1 - z) / (2 - z) ^ 2 * (∫ k in (0 : ℝ)..(1 - z), correctorKernelU ψ₁ ψ₂ k) -
    x / (2 - z) * (∫ k in (0 : ℝ)..x, correctorKernelU ψ₁ ψ₂ k) -
    (1 + x) / (2 - z) * (∫ k in x..(1 - z), correctorKernelV ψ₂ k)

/-- The corrector `g₂` for a resident centre, as the source's quadrature gives it:
`g₂(x) = ((1 - z) x / (2 - z)²) ∫₀^{1-z} u - (x / (2 - z)) ∫_x^{1-z} v
+ ((1 - x) / (2 - z)) ∫₀^x u`, with `u = correctorKernelU` and `v = correctorKernelV`. With `g₁`
it solves the second-order system `g₂ + g₁' - g₁ = (1 - x ψ₁(x) + ψ₂(x)) / (2 - z)`,
`g₁ - g₂' - g₂ = ((x - 1) ψ₁(x) + ψ₂(x) - 1) / (2 - z)` with `g₁(1 - z) = 0` and `g₂(0) = 0`.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, equation (7) and the quadrature formula for
`g₂`. -/
def correctorResident (ψ₁ ψ₂ : ℝ → ℝ) (z x : ℝ) : ℝ :=
  (1 - z) * x / (2 - z) ^ 2 * (∫ k in (0 : ℝ)..(1 - z), correctorKernelU ψ₁ ψ₂ k) -
    x / (2 - z) * (∫ k in x..(1 - z), correctorKernelV ψ₂ k) +
    (1 - x) / (2 - z) * (∫ k in (0 : ℝ)..x, correctorKernelU ψ₁ ψ₂ k)

/-- The entry `f₁(x) + z g₁(x)` of the candidate vector `F̄` for a mutant centre and a fraction
`x` of mutant leaves.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, the vector `F̄` defined before Theorem 1. -/
def candidateMutant (ψ₁ ψ₂ : ℝ → ℝ) (z x : ℝ) : ℝ :=
  leadingMutant z x + z * correctorMutant ψ₁ ψ₂ z x

/-- The entry `f₂(x) + z g₂(x)` of the candidate vector `F̄` for a resident centre and a fraction
`x` of mutant leaves.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11; preprint arXiv:2209.04572v2, Section 3.1, the vector `F̄` defined before Theorem 1. -/
def candidateResident (ψ₁ ψ₂ : ℝ → ℝ) (z x : ℝ) : ℝ :=
  leadingResident z x + z * correctorResident ψ₁ ψ₂ z x

/-- **The continuous approximation of the death-birth fixation probabilities on the star graph
is accurate to order `1 / N`.** Let `ψ₁, ψ₂ : ℝ → ℝ` be smooth on `[0, 1]`, so that under weak
selection the birth and death fitnesses of the mutants relative to the residents are
`1 + ψ₁(x) / N` and `1 + ψ₂(x) / N` at a fraction `x` of mutant leaves. There is a constant `C`,
depending on `ψ₁` and `ψ₂` but not on `N`, such that for every `N`, every fixation vector
`(p₁, p₂)` of the death-birth process on the star graph with `N` vertices (`IsFixationVector`)
and every `i < N`, the entries `p₁ i` and `p₂ i` differ from the corresponding entries
`candidateMutant` and `candidateResident` of the candidate vector at `z = 1 / N` and `x = i / N`
by at most `C / N`; equivalently, `‖F - F̄‖_∞ ≤ C / N`, where the supremum norm runs over the
`2N` entries.

Source: Poly H. da Silva and Max O. Souza, "Continuous approximations for the fixation
probability of the Moran processes on star graphs", Journal of Mathematical Biology 92 (2026),
11, Theorem 1; preprint arXiv:2209.04572v2, Section 3.1, Theorem 1, with the vector and matrix
supremum norms of its Section 1.3. -/
theorem_wanted exists_abs_fixation_sub_candidate_le (ψ₁ ψ₂ : ℝ → ℝ)
    (hψ₁ : ContDiffOn ℝ ∞ ψ₁ (Icc 0 1)) (hψ₂ : ContDiffOn ℝ ∞ ψ₂ (Icc 0 1)) :
    ∃ C : ℝ, ∀ (N : ℕ) (p₁ p₂ : ℕ → ℝ), IsFixationVector ψ₁ ψ₂ N p₁ p₂ → ∀ i < N,
      |p₁ i - candidateMutant ψ₁ ψ₂ ((N : ℝ)⁻¹) ((i : ℝ) / N)| ≤ C / N ∧
        |p₂ i - candidateResident ψ₁ ψ₂ ((N : ℝ)⁻¹) ((i : ℝ) / N)| ≤ C / N

end

end WantedExt.Biology.Ecology.StarGraphDeathBirthApproximationWanted
