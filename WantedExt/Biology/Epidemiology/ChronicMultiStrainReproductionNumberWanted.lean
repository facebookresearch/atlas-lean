/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Basic reproduction number of chronic multi-strain infections with within-host evolution

Gromov and Romero-Severson model a chronic viral infection, such as HIV, that circulates as
strains indexed by a finite nonempty type `ι`. A person infected with strain `j` is first
acute (`I_{Aj}`), then chronic (`I_{Cj}`), and within-host evolution makes the viral population
of a chronic case contain strain `i` in average fraction `α_{ij}`, where the matrix
`A = (α_{ij})` is nonnegative and column stochastic.

In the **baseline model** (their system (1)) all strains have the same phenotype, chronic cases
enter fully suppressive treatment `T` at rate `u_T`, and with population turnover `μ`,
progression rate `γ` and population fractions,

  `I_{Ai}' = φ_i S - (γ + μ) I_{Ai}`,  `I_{Ci}' = γ I_{Ai} - (u_T + μ) I_{Ci}`,
  `T' = u_T ∑_i I_{Ci} - μ T`,  `S' = μ - ∑_i φ_i S - μ S`,
  `φ_i = β_C (ξ I_{Ai} + ∑_j α_{ij} I_{Cj})`.

In the **extended model** (their system (3)) strain `i` has its own transmissibility `β_{Ci}`;
treated people `T_i` return to `I_{Ci}` at the treatment failure rate `ζ_i`; and susceptibles
enter prophylaxis `P` at rate `u_P` and leave it at rate `δ`, with protection `ψ_i` against
strain `i`, so that prophylaxis multiplies the force of infection `φ_i` on `P` by `1 - ψ_i`.

The controlled basic reproduction number is the library's `NextGenerationMatrix.R0 F V`, the
spectral radius of `F V⁻¹`, where `F` and `V` are the new-infection and transfer matrices of
the infected compartments at the disease-free equilibrium: `(I_A, I_C)` for the baseline model
and `(I_A, I_C, T)` for the extended one, as the source's proofs of Theorems 3.1 and 3.3 split
the Jacobian.

## Main statements

* `reproductionNumber_eq`: the baseline `R₀` is
  `β_C (ξ (u_T + μ) + γ) / ((γ + μ) (u_T + μ))` for every within-host mixing matrix; when
  `R₀ > 1` without treatment, some treatment rate brings it to `1` exactly when
  `ξ β_C < γ + μ`; and the extended `R₀` is
  `β̄_C (γ + ξ μ) / ((γ + μ) μ) · ρ(Q(u_P) N(u_T))`.

## References

* D. Gromov and E. O. Romero-Severson, "Within-host phenotypic evolution and the
  population-level control of chronic viral infections by treatment and prophylaxis",
  arXiv:1910.03975 (2019), Section 2 (models), Section 3 (Theorem 3.1, Definition 3.1,
  Lemma 3.2, Theorem 3.3) and Appendix B, https://doi.org/10.48550/arXiv.1910.03975.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ChronicMultiStrainReproductionNumberWanted

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The baseline model -/

/-- **New-infection matrix of the baseline model** at the disease-free equilibrium `S = 1`,
in the infected coordinates `(I_A, I_C)`, indexed by `ι ⊕ ι`: the derivative there of the rate
`β_C (ξ I_{Ai} + ∑_j α_{ij} I_{Cj}) S` at which new infections of strain `i` enter `I_{Ai}`.
Its blocks are `[[ξ β_C E, β_C A], [0, 0]]`, with `E` the identity matrix and `A = (α_{ij})`. -/
def baselineNewInfections (βC ξ : ℝ) (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks ((ξ * βC) • 1) (βC • A) 0 0

/-- **Transfer matrix of the baseline model** in the infected coordinates `(I_A, I_C)`, indexed
by `ι ⊕ ι`, so that the infected equations linearized at the disease-free equilibrium read
`baselineNewInfections βC ξ A - baselineTransfers γ μ uT`. Acute cases leave at rate `γ + μ`
and become chronic at rate `γ`; chronic cases leave at rate `u_T + μ`. Its blocks are
`[[(γ + μ) E, 0], [-γ E, (u_T + μ) E]]`. -/
def baselineTransfers (γ μ uT : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks ((γ + μ) • 1) 0 ((-γ) • 1) ((uT + μ) • 1)

/-! ### The extended model -/

/-- The prophylaxis coverage `P_DFE(u_P) = u_P / (δ + μ + u_P)` at the disease-free equilibrium
of the extended model, whose susceptible fraction there is `S_DFE = 1 - P_DFE`. -/
noncomputable def prophylaxisCoverage (δ μ uP : ℝ) : ℝ :=
  uP / (δ + μ + uP)

/-- **New-infection matrix of the extended model** at its disease-free equilibrium, in the
infected coordinates `(I_A, (I_C, T))`, indexed by `ι ⊕ (ι ⊕ ι)`: the derivative there of the
rate `(S + (1 - ψ_i) P) β_{Ci} (ξ I_{Ai} + ∑_j α_{ij} I_{Cj})` at which new infections of
strain `i` enter `I_{Ai}`. With `Ψ̄ = E - P_DFE(u_P) Ψ`, `Ψ = diag (ψ_i)` and
`B_C = diag (β_{Ci})`, its blocks are `[[ξ Ψ̄ B_C, Ψ̄ B_C A, 0], [0, 0, 0], [0, 0, 0]]`. -/
noncomputable def extendedNewInfections (βC : ι → ℝ) (ξ : ℝ) (A : Matrix ι ι ℝ)
    (ψ : ι → ℝ) (δ μ uP : ℝ) : Matrix (ι ⊕ (ι ⊕ ι)) (ι ⊕ (ι ⊕ ι)) ℝ :=
  fromBlocks (ξ • ((1 - prophylaxisCoverage δ μ uP • diagonal ψ) * diagonal βC))
    (fromCols ((1 - prophylaxisCoverage δ μ uP • diagonal ψ) * diagonal βC * A) 0) 0 0

/-- **Transfer matrix of the extended model** in the infected coordinates `(I_A, (I_C, T))`,
indexed by `ι ⊕ (ι ⊕ ι)`, so that the infected equations linearized at the disease-free
equilibrium read `extendedNewInfections βC ξ A ψ δ μ uP - extendedTransfers γ μ uT ζ`. Acute
cases leave at rate `γ + μ` and become chronic at rate `γ`; chronic cases of strain `i` leave
at rate `u_T + μ` and enter treatment at rate `u_T`; treated cases leave at rate `ζ_i + μ` and
return to `I_{Ci}` at rate `ζ_i`. With `Z = diag (ζ_i)`, its blocks are
`[[(γ + μ) E, 0, 0], [-γ E, (u_T + μ) E, -Z], [0, -u_T E, μ E + Z]]`. -/
def extendedTransfers (γ μ uT : ℝ) (ζ : ι → ℝ) : Matrix (ι ⊕ (ι ⊕ ι)) (ι ⊕ (ι ⊕ ι)) ℝ :=
  fromBlocks ((γ + μ) • 1) 0 (fromRows ((-γ) • 1) 0)
    (fromBlocks ((uT + μ) • 1) (-diagonal ζ) ((-uT) • 1) (μ • 1 + diagonal ζ))

/-- The transmissibility and prophylaxis factor
`Q(u_P) = β̄_C⁻¹ B_C (E - P_DFE(u_P) Ψ)` of the extended model, where
`β̄_C = max_i β_{Ci}`, `B_C = diag (β_{Ci})` and `Ψ = diag (ψ_i)`. -/
noncomputable def transmissionFactor [Nonempty ι] (βC ψ : ι → ℝ) (δ μ uP : ℝ) :
    Matrix ι ι ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty βC)⁻¹ •
    (diagonal βC * (1 - prophylaxisCoverage δ μ uP • diagonal ψ))

/-- The treatment factor `Δ(u_T) = (Z + (μ + u_T) E)⁻¹ (Z + μ E)` of the extended model, with
`Z = diag (ζ_i)`: the diagonal matrix of the factors `(ζ_i + μ) / (ζ_i + μ + u_T)`. -/
noncomputable def treatmentFactor (μ uT : ℝ) (ζ : ι → ℝ) : Matrix ι ι ℝ :=
  (diagonal ζ + (μ + uT) • 1)⁻¹ * (diagonal ζ + μ • 1)

/-- The progression, treatment and within-host-mixing factor
`N(u_T) = (γ + ξ μ)⁻¹ (ξ μ E + γ A Δ(u_T))` of the extended model, with `A = (α_{ij})` and
`Δ(u_T)` the `treatmentFactor`. -/
noncomputable def progressionFactor (ξ γ μ uT : ℝ) (A : Matrix ι ι ℝ) (ζ : ι → ℝ) :
    Matrix ι ι ℝ :=
  (γ + ξ * μ)⁻¹ • ((ξ * μ) • 1 + γ • (A * treatmentFactor μ uT ζ))

/-- **Basic reproduction number of chronic multi-strain infections with within-host evolution
and treatment** (Gromov and Romero-Severson, Theorem 3.1, Lemma 3.2 and Theorem 3.3).

Let the strains be indexed by a finite nonempty type `ι`, and let the within-host mixing
matrix `A = (α_{ij})` be nonnegative and column stochastic (`∑_i α_{ij} = 1`), with
`α_{ii} ≠ 0`. Let `ξ ≥ 0`, `γ ≥ 0`, `μ > 0`, `β_C ≥ 0` and `u_T ≥ 0`. Write `R₀(u_T)` for the
spectral radius of `F V⁻¹`, with `F = baselineNewInfections β_C ξ A` and
`V = baselineTransfers γ μ u_T`, the controlled basic reproduction number of the baseline
model. Then:

1. `R₀(u_T) = β_C (ξ (u_T + μ) + γ) / ((γ + μ) (u_T + μ))`, equivalently
   `ξ β_C / (γ + μ) + β_C γ / ((γ + μ) (u_T + μ))`, which does not depend on `A`.
2. If `R₀(0) > 1`, there is a treatment rate `u ≥ 0` with `R₀(u) = 1` (treatment is
   efficient) if and only if `ξ β_C < γ + μ`.
3. For the extended model, with transmissibilities `β_{Ci} ≥ 0`, treatment failure rates
   `ζ_i ≥ 0`, protections `ψ_i ∈ [0, 1]` and prophylaxis rates `δ, u_P ≥ 0`, the spectral
   radius of `F V⁻¹` for `F = extendedNewInfections β_{C·} ξ A ψ δ μ u_P` and
   `V = extendedTransfers γ μ u_T ζ` is
   `β̄_C (γ + ξ μ) / ((γ + μ) μ) · ρ(Q(u_P) N(u_T))`, where `β̄_C = max_i β_{Ci}`,
   `Q(u_P)` is the `transmissionFactor` and `N(u_T)` the `progressionFactor`, and `ρ` is the
   spectral radius (the largest modulus of a complex eigenvalue).

The positive turnover `μ` makes the disease-free equilibrium unique and the transfer matrices
invertible. The hypotheses `α_{ii} ≠ 0`, `ψ_i ∈ [0, 1]`, `δ ≥ 0` and `u_P ≥ 0` are the
source's standing assumptions on the model; none of the three conclusions needs them, so they
are named with a leading underscore.

The source proves that treatment is efficient when `ξ β_C < γ + μ` (Lemma 3.2); it does not
prove the converse.

Source: D. Gromov and E. O. Romero-Severson, "Within-host phenotypic evolution and the
population-level control of chronic viral infections by treatment and prophylaxis",
arXiv:1910.03975 (2019), systems (1) and (3), Theorem 3.1, Definition 3.1, Lemma 3.2 and
Theorem 3.3, with their proofs in Appendix B, https://doi.org/10.48550/arXiv.1910.03975. -/
theorem_wanted reproductionNumber_eq [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : A ∈ colStochastic ℝ ι) (_hA_diag : ∀ i, A i i ≠ 0) {ξ γ μ βC uT : ℝ}
    (hξ : 0 ≤ ξ) (hγ : 0 ≤ γ) (hμ : 0 < μ) (hβC : 0 ≤ βC) (huT : 0 ≤ uT)
    (βCi ζ ψ : ι → ℝ) (hβCi : ∀ i, 0 ≤ βCi i) (hζ : ∀ i, 0 ≤ ζ i)
    (_hψ : ∀ i, ψ i ∈ Set.Icc (0 : ℝ) 1) {δ uP : ℝ} (_hδ : 0 ≤ δ) (_huP : 0 ≤ uP) :
    R0 (baselineNewInfections βC ξ A) (baselineTransfers γ μ uT) =
        βC * (ξ * (uT + μ) + γ) / ((γ + μ) * (uT + μ)) ∧
      (1 < R0 (baselineNewInfections βC ξ A) (baselineTransfers γ μ 0) →
        ((∃ u, 0 ≤ u ∧ R0 (baselineNewInfections βC ξ A) (baselineTransfers γ μ u) = 1) ↔
          ξ * βC < γ + μ)) ∧
      R0 (extendedNewInfections βCi ξ A ψ δ μ uP) (extendedTransfers γ μ uT ζ) =
        Finset.univ.sup' Finset.univ_nonempty βCi * (γ + ξ * μ) / ((γ + μ) * μ) *
          (spectralRadius ℂ ((transmissionFactor βCi ψ δ μ uP *
            progressionFactor ξ γ μ uT A ζ).map (algebraMap ℝ ℂ))).toReal

end WantedExt.Biology.Epidemiology.ChronicMultiStrainReproductionNumberWanted
