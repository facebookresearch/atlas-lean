/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.Leslie
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# The small-noise stochastic growth rate and the variance penalty

Price and Jones, after Tuljapurkar, describe the fitness of a genotype in a
randomly varying environment as the stochastic growth rate
`a = lim (1/n) log |Aₙ ⋯ A₁ ζ|` of a random sequence of Leslie matrices, and
approximate it, for small serially independent fluctuations, by

`a ≈ log λ̃ - E[(ν̃ᵀ (A - Ã) ω̃)²] / (2 λ̃² (ν̃ᵀ ω̃)²)`,

with `Ã` the mean matrix, `λ̃` its dominant eigenvalue and `ν̃`, `ω̃` its left
and right eigenvectors. The sources state this with `≈`, no error order and
no conditions on the noise distribution, and the page claims no more, so the
approximation itself is not stated here as a theorem: `tuljapurkarApprox` is
the right-hand side as a definition, and what is stated are the page's
consequences about it, together with the page's warning about the exact rate.

`stochasticGrowthRate` is the page's `a`, `tuljapurkarApprox` the small-noise
expression written through the identity the page gives for the Kronecker
quadratic form, and the statements are: the single-entry form with the
eigenvalue sensitivity `ν̃ᵢ ω̃ⱼ`, the variance penalty (same mean, larger
variance of one vital rate, strictly smaller approximation), the ordering of
the three fertility lotteries of the source's Table 1, and the page's warning
that the exact rate is not a function of the mean and the variance alone.

Sources: Michael Holton Price and James Holland Jones, "Fitness-maximizers
employ pessimistic probability weighting for decisions under risk",
Evolutionary Human Sciences 2 (2020), e28,
https://doi.org/10.1017/ehs.2020.28: Section 5, Equations (6) to (13), the
sensitivity formula after Equation (13) and Table 1; and Shripad
Tuljapurkar, "Population dynamics in variable environments. III. Evolutionary
dynamics of r-selection", Theoretical Population Biology 21 (1982), 141-165,
https://doi.org/10.1016/0040-5809(82)90010-7, for the original approximation.
-/

namespace WantedExt.Biology.PopulationDynamics.SmallNoiseGrowthWanted

open Filter Topology MeasureTheory Matrix MathlibExt.Biology.Ecology.Leslie

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The **stochastic growth rate** of a sequence of nonnegative matrices along
the initial age vector `ζ`: the limit of `(1/m) log (∑ᵢ (Aₘ ⋯ A₁ ζ)ᵢ)`, the total size of the projected
population; for the nonnegative vectors of the page this is the page's
`|Aₘ ⋯ A₁ ζ|`. -/
noncomputable def stochasticGrowthRate (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ζ : Fin n → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ =>
    (m : ℝ)⁻¹ *
      Real.log (∑ i, (((List.range m).foldr (fun k B => A k * B) 1) *ᵥ ζ) i)

/-- **Tuljapurkar's small-noise expression**: the right-hand side of the
page's approximation, with the Kronecker quadratic form written as
`E[(ν̃ᵀ (A - Ã) ω̃)²]`, as the page does. -/
noncomputable def tuljapurkarApprox (P : Measure Ω)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (ν ω : Fin n → ℝ) : ℝ :=
  Real.log lam -
    (∫ x, (∑ i, ∑ j, ν i * (A x i j - ∫ y, A y i j ∂P) * ω j) ^ 2 ∂P) /
      (2 * lam ^ 2 * (∑ i, ν i * ω i) ^ 2)

/-- **The single-entry form** (Price and Jones, the formula after Equation
(13)). When only the entry `(i, j)` fluctuates and the eigenvectors are
normalized by `ν̃ᵀ ω̃ = 1`, the small-noise expression is
`log λ̃ - (ν̃ᵢ ω̃ⱼ)² σ² / (2 λ̃²)`, with `ν̃ᵢ ω̃ⱼ` the sensitivity of `λ̃` to
that entry.

Source: M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic
probability weighting for decisions under risk", Evol. Hum. Sci. 2 (2020),
e28, Section 5, the sensitivity formula after Equation (13). -/
theorem_wanted tuljapurkarApprox_single_entry (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hlam : 0 < lam) (ν ω : Fin n → ℝ) (hνω : ∑ i, ν i * ω i = 1)
    (i j : Fin n) (σ : ℝ)
    (hfix : ∀ x, ∀ k l, (k, l) ≠ (i, j) → A x k l = ∫ y, A y k l ∂P)
    (hvar : ∫ x, (A x i j - ∫ y, A y i j ∂P) ^ 2 ∂P = σ ^ 2) :
    tuljapurkarApprox P A lam ν ω =
      Real.log lam - (ν i * ω j) ^ 2 * σ ^ 2 / (2 * lam ^ 2)

/-- **The variance penalty on a vital rate** (Price and Jones, Section 5).
Among strategies with the same mean matrix that differ only in the variance
of one entry, with nonzero sensitivity there, the small-noise expression
strictly decreases as that variance grows.

Source: M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic
probability weighting for decisions under risk", Evol. Hum. Sci. 2 (2020),
e28, Section 5. -/
theorem_wanted tuljapurkarApprox_lt_of_variance_lt (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Ω → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hlam : 0 < lam) (ν ω : Fin n → ℝ) (hνω : ∑ i, ν i * ω i = 1)
    (i j : Fin n) (hsens : ν i * ω j ≠ 0)
    (hmean : ∀ k l, (∫ y, A y k l ∂P) = ∫ y, B y k l ∂P)
    (hfixA : ∀ x, ∀ k l, (k, l) ≠ (i, j) → A x k l = ∫ y, A y k l ∂P)
    (hfixB : ∀ x, ∀ k l, (k, l) ≠ (i, j) → B x k l = ∫ y, B y k l ∂P)
    (hvar : (∫ x, (A x i j - ∫ y, A y i j ∂P) ^ 2 ∂P) <
      ∫ x, (B x i j - ∫ y, B y i j ∂P) ^ 2 ∂P) :
    tuljapurkarApprox P B lam ν ω < tuljapurkarApprox P A lam ν ω

/-- **The three fertility lotteries** (Price and Jones, Table 1). For the
two-class Leslie matrix with fertilities `(F, 1/2)` and survival `1/2`, the
lotteries with mean fertility `3/2` and standard deviations `0`, `1/2` and
`1` — a point mass at `3/2`, equal chances of `1` and `2`, and equal chances
of `1/2` and `5/2` — have strictly decreasing small-noise expressions, each
law being a mean-preserving spread of the one before.

Source: M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic
probability weighting for decisions under risk", Evol. Hum. Sci. 2 (2020),
e28, Table 1 with Section 5. -/
theorem_wanted tuljapurkarApprox_table_one (P : Measure Ω)
    [IsProbabilityMeasure P] (lam : ℝ) (hlam : 0 < lam) (ν ω : Fin 2 → ℝ)
    (hνω : ∑ i, ν i * ω i = 1) (hsens : ν 0 * ω 0 ≠ 0)
    (A₀ A₁ A₂ : Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ x, A₀ x = leslieMatrix (fun j => if j = 0 then 3 / 2 else 1 / 2)
        (fun _ => 1 / 2) ∧
      A₁ x = leslieMatrix (fun j => if j = 0 then A₁ x 0 0 else 1 / 2)
        (fun _ => 1 / 2) ∧
      A₂ x = leslieMatrix (fun j => if j = 0 then A₂ x 0 0 else 1 / 2)
        (fun _ => 1 / 2))
    (hmean : (∫ x, A₁ x 0 0 ∂P) = 3 / 2 ∧ (∫ x, A₂ x 0 0 ∂P) = 3 / 2)
    (hvar : (∫ x, (A₁ x 0 0 - 3 / 2) ^ 2 ∂P) = 1 / 4 ∧
      (∫ x, (A₂ x 0 0 - 3 / 2) ^ 2 ∂P) = 1) :
    tuljapurkarApprox P A₂ lam ν ω < tuljapurkarApprox P A₁ lam ν ω ∧
      tuljapurkarApprox P A₁ lam ν ω < tuljapurkarApprox P A₀ lam ν ω

/-- **The exact rate is not a function of the mean and the variance** (Price
and Jones, Section 5, as the page records). For the two-class Leslie matrix
with fertilities `(F, 1/2)` and survival `1/2`, there are two fertility laws
with the same mean `3/2` and the same standard deviation `1` whose stochastic
growth rates differ: one concentrated near `1.468` with a rare large value
beats equal chances of `1` and `2`.

Source: M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic
probability weighting for decisions under risk", Evol. Hum. Sci. 2 (2020),
e28, Section 5 with Table 1. -/
theorem_wanted exists_same_variance_different_growthRate :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F G : ℕ → Ω → ℝ)
      (ζ : Fin 2 → ℝ),
      (∀ x, 0 ≤ ζ x) ∧ ζ ≠ 0 ∧
      (∀ k, (∫ x, F k x ∂P) = 3 / 2) ∧ (∀ k, (∫ x, G k x ∂P) = 3 / 2) ∧
      (∀ k, (∫ x, (F k x - 3 / 2) ^ 2 ∂P) = 1) ∧
      (∀ k, (∫ x, (G k x - 3 / 2) ^ 2 ∂P) = 1) ∧
      ∀ᵐ x ∂P,
        stochasticGrowthRate
            (fun k => leslieMatrix (fun j => if j = 0 then G k x else 1 / 2)
              (fun _ => 1 / 2)) ζ <
          stochasticGrowthRate
            (fun k => leslieMatrix (fun j => if j = 0 then F k x else 1 / 2)
              (fun _ => 1 / 2)) ζ

end WantedExt.Biology.PopulationDynamics.SmallNoiseGrowthWanted
