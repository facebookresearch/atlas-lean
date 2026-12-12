/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-!
# Age-structured contact matrices and reproduction numbers

This module formalizes the finite age-group force of infection and next-generation matrix used
in age-structured epidemic models. For a group `i` with population `Nᵢ`, susceptibility `σᵢ`,
contact rate `cᵢⱼ` with group `j`, and infectious duration `Dᵢ`, the force of infection and
next-generation matrix are

* `λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ`,
* `Kᵢⱼ = q σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ`.

Under contact reciprocity `Nᵢ cᵢⱼ = Nⱼ cⱼᵢ`, the latter is `q σᵢ cⱼᵢ Dⱼ`. Susceptible fractions
scale the rows of `K`, and for constant susceptibility and infectious duration, `K` is diagonally
similar to a scalar multiple of the contact matrix. The spectral radius of `K` is the basic
reproduction number; `isHurwitz_sub_iff_reproductionNumber_lt_one` reuses the project's proved
van den Driessche--Watmough threshold theorem for every factorization `K = F V⁻¹`.

The latent period does not enter these formulas when every exposed individual eventually becomes
infectious: it changes the calendar-time growth rate, not the number of secondary infections.

## Main definitions

* `Model.forceOfInfection`
* `Model.nextGenerationMatrix`
* `Model.reproductionNumber`

## Main results

* `age_structured_force_of_infection_and_next_generation_matrix`
* `Model.nextGenerationMatrix_uniform`
* `Model.isHurwitz_sub_iff_reproductionNumber_lt_one`

## References

* M. Baguelin, S. Flasche, A. Camacho, N. Demiris, E. Miller and W. J. Edmunds, *Assessing optimal
  target populations for influenza vaccination programmes: an evidence synthesis and modelling
  study*, PLoS Medicine 10 (2013), e1001527, Methods, “Transmission Model”, “Epidemiological Model”
  and Eq. (4), doi:10.1371/journal.pmed.1001527, PMCID PMC3793005.
* K. T. Eames, N. L. Tilston, E. Brooks-Pollock and W. J. Edmunds, *Measured dynamic social contact
  patterns explain the spread of H1N1v influenza*, PLoS Computational Biology 8 (2012), e1002425,
  Methods, “Dynamic Disease Model”, doi:10.1371/journal.pcbi.1002425, PMCID PMC3297563.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria
  for compartmental models of disease transmission*, Mathematical Biosciences 180 (2002), 29--48,
  Lemma 1 and Theorem 2.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Domains.Biology.Epidemiology.AgeStructuredContactMatrix

variable {ι : Type*}

/-- Data of a finite age-group contact model. -/
structure Model (ι : Type*) where
  /-- Population size `Nᵢ` of age group `i`. -/
  population : ι → ℝ
  /-- Per-capita contact rate `cᵢⱼ` from an individual in group `i` to group `j`. -/
  contact : Matrix ι ι ℝ
  /-- Relative susceptibility `σᵢ` of age group `i`. -/
  susceptibility : ι → ℝ
  /-- Expected infectious duration `Dᵢ` of an infected individual in group `i`. -/
  infectiousDuration : ι → ℝ

variable (m : Model ι)

/-- Admissible epidemiological data: positive group populations and nonnegative contact rates,
susceptibilities and infectious durations. -/
def Model.IsAdmissible : Prop :=
  (∀ i, 0 < m.population i) ∧
    (∀ i j, 0 ≤ m.contact i j) ∧
    (∀ i, 0 ≤ m.susceptibility i) ∧
    ∀ i, 0 ≤ m.infectiousDuration i

/-- Contact reciprocity: `Nᵢ cᵢⱼ = Nⱼ cⱼᵢ`, so cross-group contacts have the same total count
when recorded from either participating group. -/
def Model.IsReciprocal : Prop :=
  ∀ i j, m.population i * m.contact i j = m.population j * m.contact j i

/-- The force of infection `λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ` on one susceptible in group `i`, for a
vector `I` of infectious counts and per-contact transmissibility `q`. -/
noncomputable def Model.forceOfInfection [Fintype ι] (q : ℝ) (I : ι → ℝ) (i : ι) : ℝ :=
  q * m.susceptibility i * ∑ j, m.contact i j * (I j / m.population j)

/-- The age-group next-generation matrix
`Kᵢⱼ = q σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ`: the expected group-`i` infections produced by one group-`j`
infectious individual in a fully susceptible population. -/
noncomputable def Model.nextGenerationMatrix (q : ℝ) : Matrix ι ι ℝ :=
  fun i j => q * m.susceptibility i * m.contact i j *
    (m.population i / m.population j) * m.infectiousDuration j

/-- The next-generation matrix when the susceptible fraction of group `i` is `sᵢ`: multiplication
by `diagonal s` scales row `i` by `sᵢ`. For pre-existing immune fraction `πᵢ`, take
`sᵢ = 1 - πᵢ`. -/
noncomputable def Model.nextGenerationMatrixAtFractions [Fintype ι] [DecidableEq ι]
    (q : ℝ) (s : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal s * m.nextGenerationMatrix q

/-- The basic reproduction number `R₀ = ρ(K)`, the real spectral radius of the complexification of
the age-group next-generation matrix. -/
noncomputable def Model.reproductionNumber [Fintype ι] (q : ℝ) : ℝ :=
  (spectralRadius ℂ ((m.nextGenerationMatrix q).map (algebraMap ℝ ℂ))).toReal

/-- The defining entry formula of the next-generation matrix. -/
lemma Model.nextGenerationMatrix_apply (q : ℝ) (i j : ι) :
    m.nextGenerationMatrix q i j = q * m.susceptibility i * m.contact i j *
      (m.population i / m.population j) * m.infectiousDuration j := rfl

/-- Under contact reciprocity and nonzero populations,
`Kᵢⱼ = q σᵢ cⱼᵢ Dⱼ`: a group-`j` infective meets group `i` at rate `cⱼᵢ`. -/
lemma Model.nextGenerationMatrix_eq_of_reciprocal (hN : ∀ i, m.population i ≠ 0)
    (hrec : m.IsReciprocal) (q : ℝ) (i j : ι) :
    m.nextGenerationMatrix q i j =
      q * m.susceptibility i * m.contact j i * m.infectiousDuration j := by
  have h : m.contact i j * (m.population i / m.population j) = m.contact j i := by
    calc
      m.contact i j * (m.population i / m.population j) =
          (m.population i * m.contact i j) / m.population j := by ring
      _ = m.contact j i := (div_eq_iff (hN j)).2 (by
        simpa [mul_comm] using hrec i j)
  calc
    m.nextGenerationMatrix q i j =
        q * m.susceptibility i *
          (m.contact i j * (m.population i / m.population j)) * m.infectiousDuration j := by
      simp only [Model.nextGenerationMatrix]
      ring
    _ = q * m.susceptibility i * m.contact j i * m.infectiousDuration j := by rw [h]

/-- The next-generation matrix is entrywise nonnegative for nonnegative transmissibility and
admissible model data. -/
lemma Model.nextGenerationMatrix_nonneg {q : ℝ} (hq : 0 ≤ q) (hm : m.IsAdmissible) (i j : ι) :
    0 ≤ m.nextGenerationMatrix q i j := by
  rcases hm with ⟨hN, hC, hσ, hD⟩
  simp only [Model.nextGenerationMatrix]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hq (hσ i)) (hC i j))
      (div_nonneg (hN i).le (hN j).le))
    (hD j)

/-- `K(q) = q K(1)`: the next-generation matrix is linear in transmissibility. -/
lemma Model.nextGenerationMatrix_smul (q : ℝ) :
    m.nextGenerationMatrix q = q • m.nextGenerationMatrix 1 := by
  ext i j
  simp [Model.nextGenerationMatrix]
  ring

/-- Susceptible fractions multiply the corresponding rows of the next-generation matrix. -/
lemma Model.nextGenerationMatrixAtFractions_apply [Fintype ι] [DecidableEq ι]
    (q : ℝ) (s : ι → ℝ) (i j : ι) :
    m.nextGenerationMatrixAtFractions q s i j = s i * m.nextGenerationMatrix q i j := by
  simp [Model.nextGenerationMatrixAtFractions, diagonal_mul]

/-- If every group has susceptibility `σ` and infectious duration `D`, then
`K = diag(N) (q σ D C) diag(N)⁻¹`; hence `K` is similar to the scalar multiple `q σ D C` of the
contact matrix. -/
lemma Model.nextGenerationMatrix_uniform [Fintype ι] [DecidableEq ι] (q σ D : ℝ)
    (hN : ∀ i, m.population i ≠ 0) (hσ : m.susceptibility = fun _ => σ)
    (hD : m.infectiousDuration = fun _ => D) :
    m.nextGenerationMatrix q =
      diagonal m.population * ((q * σ * D) • m.contact) * (diagonal m.population)⁻¹ := by
  have hinv : (diagonal m.population)⁻¹ = diagonal (fun i => (m.population i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hN i]
      · simp [hij])
  rw [hinv]
  ext i j
  simp [Model.nextGenerationMatrix, diagonal_mul, mul_diagonal, hσ, hD]
  ring

/-- The spectral radius of `K` gives the exact Hurwitz threshold for the linearized infected
subsystem. If `F` is entrywise nonnegative, `V` is a nonsingular M-matrix, and
`K = F V⁻¹`, then `F - V` is Hurwitz exactly when `ρ(K) < 1`. -/
lemma Model.isHurwitz_sub_iff_reproductionNumber_lt_one [Fintype ι] [DecidableEq ι]
    {q : ℝ} {F V : Matrix ι ι ℝ} (hF : ∀ i j, 0 ≤ F i j)
    (hV : V.IsNonsingularMMatrix) (hK : F * V⁻¹ = m.nextGenerationMatrix q) :
    (F - V).IsHurwitz ↔ m.reproductionNumber q < 1 := by
  rw [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hF hV]
  simp only [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0,
    Model.reproductionNumber, hK]

/-- **Age-structured force of infection and next-generation matrix.** For nonnegative admissible
data and reciprocal contacts, the next-generation matrix is entrywise nonnegative, its `(i, j)`
entry is `q σᵢ cⱼᵢ Dⱼ`, it scales linearly with transmissibility, susceptible fractions scale its
rows, and its spectral radius gives the exact Hurwitz threshold for every new-infection/transition
factorization `K = F V⁻¹`.

Sources: Baguelin et al. (2013), Methods, “Transmission Model”, “Epidemiological Model” and Eq. (4);
Eames et al. (2012), Methods, “Dynamic Disease Model”; van den Driessche--Watmough (2002), Lemma 1
and Theorem 2. -/
theorem age_structured_force_of_infection_and_next_generation_matrix [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : 0 ≤ q) (hm : m.IsAdmissible) (hrec : m.IsReciprocal) :
    (∀ (I : ι → ℝ) i, m.forceOfInfection q I i =
      q * m.susceptibility i * ∑ j, m.contact i j * (I j / m.population j)) ∧
    (∀ i j, 0 ≤ m.nextGenerationMatrix q i j) ∧
    (∀ i j, m.nextGenerationMatrix q i j =
      q * m.susceptibility i * m.contact j i * m.infectiousDuration j) ∧
    m.nextGenerationMatrix q = q • m.nextGenerationMatrix 1 ∧
    (∀ s i j, m.nextGenerationMatrixAtFractions q s i j =
      s i * m.nextGenerationMatrix q i j) ∧
    ∀ (F V : Matrix ι ι ℝ), (∀ i j, 0 ≤ F i j) → V.IsNonsingularMMatrix →
      F * V⁻¹ = m.nextGenerationMatrix q →
      ((F - V).IsHurwitz ↔ m.reproductionNumber q < 1) := by
  refine ⟨fun _ _ => rfl, m.nextGenerationMatrix_nonneg hq hm,
    fun i j => m.nextGenerationMatrix_eq_of_reciprocal (fun k => (hm.1 k).ne') hrec q i j,
    m.nextGenerationMatrix_smul q, m.nextGenerationMatrixAtFractions_apply q, ?_⟩
  intro F V hF hV hK
  exact m.isHurwitz_sub_iff_reproductionNumber_lt_one hF hV hK

end Domains.Biology.Epidemiology.AgeStructuredContactMatrix
