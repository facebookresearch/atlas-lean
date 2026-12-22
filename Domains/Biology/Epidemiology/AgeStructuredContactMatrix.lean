/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Age-structured contact matrices and reproduction numbers

This module formalizes the age-structured SEIR model with a contact matrix and its
next-generation matrix. Age group `i` has population `Nᵢ`, relative susceptibility `σᵢ`, contact
rates `cᵢⱼ` with group `j` and expected infectious duration `Dᵢ`; exposed individuals become
infectious at a common rate `ν`, and `q` is the transmissibility. With `Sᵢ`, `Eᵢ`, `Iᵢ`
susceptible, exposed and infectious individuals and the force of infection
`λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ`, the model is

  `Sᵢ' = -λᵢ Sᵢ`,   `Eᵢ' = λᵢ Sᵢ - ν Eᵢ`,   `Iᵢ' = ν Eᵢ - Iᵢ / Dᵢ`.

At a disease-free state `(S, 0, 0)`, the Jacobian of this field restricted to the infected
compartments `(E, I)` is `F - V`, with

  `F = [[0, B], [0, 0]]`,  `Bᵢⱼ = q σᵢ cᵢⱼ Sᵢ / Nⱼ`,   `V = [[ν 1, 0], [-ν 1, diag(1 / D)]]`,

and `F V⁻¹ = [[B diag(D), B diag(D)], [0, 0]]`. At the disease-free equilibrium `S = N`,
`B diag(D)` is the next-generation matrix `Kᵢⱼ = q σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ`, so the basic
reproduction number `R₀ = ρ(F V⁻¹)` equals `ρ(K)` when `ν` and every `Dᵢ` are nonzero. For
`q ≥ 0`, positive `Nᵢ`, `Dᵢ` and `ν`, and nonnegative `cᵢⱼ` and `σᵢ`, `F` is nonnegative, `V` is a
nonsingular M-matrix, and `F - V` is Hurwitz exactly when `R₀ < 1`. At other susceptible numbers
`S`, `B diag(D) = diag(S / N) K` when every `Nᵢ` is nonzero: susceptible fractions scale the rows
of `K`. The latent rate `ν` does not enter `K`. The block of the Jacobian on the
susceptible compartments is zero, since every disease-free state is an equilibrium, so the threshold
concerns the linearized infected subsystem.

## Main definitions

* `Model.forceOfInfection`, `Model.field`: the force of infection and the SEIR field.
* `Model.newInfectionMatrix`, `Model.transitionMatrix`, `Model.jacobian`: `F`, `V` and the
  Jacobian at a disease-free state.
* `Model.nextGenerationMatrix`, `Model.reproductionNumber`: `K` and `R₀ = ρ(F V⁻¹)`.

## Main results

* `Model.hasFDerivAt_field_diseaseFreeState`: the Jacobian of the field at `(S, 0, 0)`.
* `Model.newInfectionMatrix_mul_inv_transitionMatrix`, `Model.infectionRate_eq_diagonal_mul`,
  `Model.infectionRate_mul_diagonal`: `F V⁻¹`, and the row scaling by `S / N` of `F` and `K`.
* `Model.reproductionNumber_eq_spectralRadius`, `Model.isHurwitz_sub_iff_reproductionNumber_lt_one`:
  `R₀ = ρ(K)` and the threshold.
* `Model.reproductionNumber_eq_mul`, `Model.reproductionNumber_uniform`: `R₀` is linear in `q`,
  and equals `q σ D ρ(C)` for constant susceptibility and infectious duration.
* `age_structured_force_of_infection_and_next_generation_matrix`: these results together.

## References

* K. T. Eames, N. L. Tilston, E. Brooks-Pollock and W. J. Edmunds, *Measured dynamic social contact
  patterns explain the spread of H1N1v influenza*, PLoS Computational Biology 8 (2012), e1002425,
  Methods, “Dynamic Disease Model”, doi:10.1371/journal.pcbi.1002425, PMCID PMC3297563.
* M. Baguelin, S. Flasche, A. Camacho, N. Demiris, E. Miller and W. J. Edmunds, *Assessing optimal
  target populations for influenza vaccination programmes: an evidence synthesis and modelling
  study*, PLoS Medicine 10 (2013), e1001527, Methods, “Transmission Model”, “Epidemiological Model”
  and Eq. (4), doi:10.1371/journal.pmed.1001527, PMCID PMC3793005.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria
  for compartmental models of disease transmission*, Mathematical Biosciences 180 (2002), 29--48,
  Lemma 1 and Theorem 2.
-/

@[expose] public section

open Matrix
open scoped BigOperators Pointwise

namespace Domains.Biology.Epidemiology.AgeStructuredContactMatrix

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

variable {ι : Type*}

/-! ### Spectral radius lemmas -/

section SpectralRadius

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- `ρ(c A) = |c| ρ(A)` for a real scalar `c` and a real matrix `A`. -/
private theorem spectralRadius_smul_map (c : ℝ) (A : Matrix κ κ ℝ) :
    spectralRadius ℂ ((c • A).map (algebraMap ℝ ℂ)) =
      ‖(c : ℂ)‖₊ * spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) := by
  classical
  have hmap : (c • A).map (algebraMap ℝ ℂ) = (c : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hmap]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hσ : spectrum ℂ ((c : ℂ) • A.map (algebraMap ℝ ℂ)) =
        (c : ℂ) • spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
      simpa using spectrum.unit_smul_eq_smul (A.map (algebraMap ℝ ℂ)) (Units.mk0 (c : ℂ) hc')
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hσ, ← Set.image_smul,
      iSup_image, ENNReal.mul_iSup]
    refine iSup_congr fun μ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ => ?_
    rw [smul_eq_mul, nnNorm_mul, ENNReal.coe_mul]

/-- Similarity preserves the spectral radius: `ρ(P A P⁻¹) = ρ(A)` for invertible `P`. -/
private theorem spectralRadius_conj {P : Matrix κ κ ℝ} (hP : IsUnit P) (A : Matrix κ κ ℝ) :
    spectralRadius ℂ ((P * A * P⁻¹).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) := by
  set f := (algebraMap ℝ ℂ).mapMatrix (m := κ)
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hW : IsUnit (f P) := hP.map f
  have hinv : f P⁻¹ = (f P)⁻¹ :=
    (Matrix.inv_eq_left_inv (by rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one])).symm
  have hσ : spectrum ℂ (f (P * A * P⁻¹)) = spectrum ℂ (f A) := by
    have h : f (P * A * P⁻¹) = ((hW.unit : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) * f A *
        ((hW.unit⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
      rw [Matrix.coe_units_inv, IsUnit.unit_spec, map_mul, map_mul, hinv]
    rw [h, spectrum.units_conjugate]
  simp only [f, RingHom.mapMatrix_apply] at hσ
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]

omit [DecidableEq κ] in
/-- `ρ([[A, A], [0, 0]]) = ρ(A)`: the block upper-triangular matrix has the eigenvalues of `A`
and possibly `0`. -/
private theorem spectralRadius_fromBlocks_self_zero (A : Matrix κ κ ℝ) :
    spectralRadius ℂ ((fromBlocks A A 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) := by
  classical
  have h : quasispectrum ℂ
      ((fromBlocks A A 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).map (algebraMap ℝ ℂ)) =
      quasispectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    ext μ
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, fromBlocks_map,
      Matrix.map_zero _ (map_zero _), Set.mem_union, Set.mem_union, Set.mem_singleton_iff,
      mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      charpoly_fromBlocks_zero₂₁, charpoly_zero, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (eq_zero_of_pow_eq_zero h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  simp only [spectralRadius, h]

end SpectralRadius

/-! ### The model -/

/-- **An age-structured SEIR contact model.** Its data are, for a type `ι` of age groups, the
population `Nᵢ`, contact rates `cᵢⱼ`, relative susceptibilities `σᵢ`, expected infectious
durations `Dᵢ`, and the common rate `ν` at which exposed individuals become infectious. -/
structure Model (ι : Type*) where
  /-- Population size `Nᵢ` of age group `i`. -/
  population : ι → ℝ
  /-- Per-capita contact rate `cᵢⱼ` from an individual in group `i` to group `j`. -/
  contact : Matrix ι ι ℝ
  /-- Relative susceptibility `σᵢ` of age group `i`. -/
  susceptibility : ι → ℝ
  /-- Expected infectious duration `Dᵢ` of an infectious individual in group `i`. -/
  infectiousDuration : ι → ℝ
  /-- Rate `ν` at which an exposed individual becomes infectious. -/
  latentRate : ℝ

variable (m : Model ι)

/-- Admissible epidemiological data: positive group populations `Nᵢ`, nonnegative contact rates
`cᵢⱼ` and susceptibilities `σᵢ`, positive infectious durations `Dᵢ` and a positive latent rate
`ν`. -/
def Model.IsAdmissible : Prop :=
  (∀ i, 0 < m.population i) ∧
    (∀ i j, 0 ≤ m.contact i j) ∧
    (∀ i, 0 ≤ m.susceptibility i) ∧
    (∀ i, 0 < m.infectiousDuration i) ∧
    0 < m.latentRate

/-- Contact reciprocity: `Nᵢ cᵢⱼ = Nⱼ cⱼᵢ`, so cross-group contacts have the same total count
when recorded from either participating group. -/
def Model.IsReciprocal : Prop :=
  ∀ i j, m.population i * m.contact i j = m.population j * m.contact j i

/-- **The force of infection.** For transmissibility `q` and infectious numbers `I`, the force of
infection on one susceptible of group `i` is `λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ`.

Eames et al. (2012), Methods, “Dynamic Disease Model”, use the per-capita force of infection
`λᵢ = τ ∑ j, Bᵢⱼ Iⱼ / nⱼ`: this is `λᵢ` with `q σᵢ = τ`, `c = B` and `N = n`. In Baguelin et al.
(2013), Eq. (4), a symmetric per-pair contact rate multiplies the infectious counts `Iⱼ`; that rate
is `cᵢⱼ / Nⱼ` here. -/
noncomputable def Model.forceOfInfection [Fintype ι] (q : ℝ) (I : ι → ℝ) (i : ι) : ℝ :=
  q * m.susceptibility i * ∑ j, m.contact i j * (I j / m.population j)

/-- **The age-structured SEIR field.** For transmissibility `q` and a state `x` whose entries
`x (Sum.inl (Sum.inl i))`, `x (Sum.inl (Sum.inr i))` and `x (Sum.inr i)` are the exposed,
infectious and susceptible numbers `Eᵢ`, `Iᵢ` and `Sᵢ` of group `i`, with the force of infection
`λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ` (`forceOfInfection`), the field is `Eᵢ' = λᵢ Sᵢ - ν Eᵢ`,
`Iᵢ' = ν Eᵢ - Iᵢ / Dᵢ` and `Sᵢ' = -λᵢ Sᵢ`. The recovered compartment is omitted because it does
not feed back into these equations. -/
noncomputable def Model.field [Fintype ι] (q : ℝ) (x : (ι ⊕ ι) ⊕ ι → ℝ) :
    (ι ⊕ ι) ⊕ ι → ℝ :=
  Sum.elim
    (Sum.elim
      (fun i => m.forceOfInfection q (fun j => x (Sum.inl (Sum.inr j))) i * x (Sum.inr i) -
        m.latentRate * x (Sum.inl (Sum.inl i)))
      (fun i => m.latentRate * x (Sum.inl (Sum.inl i)) -
        x (Sum.inl (Sum.inr i)) / m.infectiousDuration i))
    (fun i => -(m.forceOfInfection q (fun j => x (Sum.inl (Sum.inr j))) i * x (Sum.inr i)))

/-- **A disease-free state.** The state with susceptible numbers `Sᵢ` (entries `Sum.inr i`) and no
exposed or infectious individuals (entries `Sum.inl _` equal to `0`). -/
def diseaseFreeState (S : ι → ℝ) : (ι ⊕ ι) ⊕ ι → ℝ :=
  Sum.elim 0 S

/-- **The disease-free equilibrium** `(N, 0, 0)`: every individual of group `i` is susceptible. -/
def Model.dfe : (ι ⊕ ι) ⊕ ι → ℝ :=
  diseaseFreeState m.population

/-- **New-infection rates.** For transmissibility `q` and susceptible numbers `S`, the `(i, j)`
entry `q σᵢ cᵢⱼ Sᵢ / Nⱼ` is the rate of new group-`i` infections per group-`j` infectious
individual. -/
noncomputable def Model.infectionRate (q : ℝ) (S : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => q * m.susceptibility i * m.contact i j * (S i / m.population j)

/-- **The new-infection matrix `F`.** For transmissibility `q` and susceptible numbers `S`, the
matrix on the infected compartments (exposed `Sum.inl i`, infectious `Sum.inr i`) with the
new-infection rates `Bᵢⱼ = q σᵢ cᵢⱼ Sᵢ / Nⱼ` (`infectionRate`) from infectious into exposed
compartments and zero elsewhere: `F = [[0, B], [0, 0]]`. -/
noncomputable def Model.newInfectionMatrix (q : ℝ) (S : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 (m.infectionRate q S) 0 0

/-- **The transition matrix `V`.** On the infected compartments (exposed `Sum.inl i`, infectious
`Sum.inr i`), `V = [[ν 1, 0], [-ν 1, diag(1 / D)]]`: exposed individuals leave at rate `ν` into
the infectious compartment of their group, which they leave at rate `1 / Dᵢ`. -/
noncomputable def Model.transitionMatrix [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (m.latentRate • 1) 0 (-(m.latentRate • 1))
    (diagonal fun i => (m.infectiousDuration i)⁻¹)

/-- **The Jacobian at a disease-free state.** For transmissibility `q` and susceptible numbers
`S`, the block matrix on `(ι ⊕ ι) ⊕ ι` (infected compartments first) with blocks `F - V`, `0`,
`[0, -B]` and `0`, where `F = newInfectionMatrix q S`, `V = transitionMatrix` and
`B = infectionRate q S`. By `hasFDerivAt_field_diseaseFreeState` it is the Jacobian of `field q`
at `diseaseFreeState S`. -/
noncomputable def Model.jacobian [DecidableEq ι] (q : ℝ) (S : ι → ℝ) :
    Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ :=
  fromBlocks (m.newInfectionMatrix q S - m.transitionMatrix) 0
    (fromCols 0 (-m.infectionRate q S)) 0

/-- The age-group next-generation matrix `Kᵢⱼ = q σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ`: the expected group-`i`
infections produced by one group-`j` infectious individual in a fully susceptible population. -/
noncomputable def Model.nextGenerationMatrix (q : ℝ) : Matrix ι ι ℝ :=
  fun i j => q * m.susceptibility i * m.contact i j *
    (m.population i / m.population j) * m.infectiousDuration j

/-- **The basic reproduction number** `R₀ = ρ(F V⁻¹)`: the base `R0` of the new-infection matrix
`F = newInfectionMatrix q N` at the disease-free equilibrium and the transition matrix
`V = transitionMatrix`. -/
noncomputable def Model.reproductionNumber [Fintype ι] [DecidableEq ι] (q : ℝ) : ℝ :=
  R0 (m.newInfectionMatrix q m.population) m.transitionMatrix

/-! ### The field at disease-free states -/

/-- **Disease-free states are equilibria.** For every transmissibility `q` and susceptible
numbers `S`, `field q (diseaseFreeState S) = 0`. -/
theorem Model.field_diseaseFreeState [Fintype ι] (q : ℝ) (S : ι → ℝ) :
    m.field q (diseaseFreeState S) = 0 := by
  funext x
  rcases x with (i | i) | i <;>
    simp [Model.field, Model.forceOfInfection, diseaseFreeState]

/-- **The Jacobian at a disease-free state.** For every transmissibility `q` and susceptible
numbers `S`, `field q` has derivative `jacobian q S` (as a linear map) at `diseaseFreeState S`;
in particular its block on the infected compartments is `F - V` with
`F = newInfectionMatrix q S` and `V = transitionMatrix`. -/
theorem Model.hasFDerivAt_field_diseaseFreeState [Fintype ι] [DecidableEq ι] (q : ℝ)
    (S : ι → ℝ) :
    HasFDerivAt (m.field q) (LinearMap.toContinuousLinearMap (toLin' (m.jacobian q S)))
      (diseaseFreeState S) := by
  set x₀ : (ι ⊕ ι) ⊕ ι → ℝ := diseaseFreeState S with hx₀
  have hlam : ∀ i, HasFDerivAt (fun x : (ι ⊕ ι) ⊕ ι → ℝ =>
      q * m.susceptibility i * ∑ j, m.contact i j * (x (Sum.inl (Sum.inr j)) * (m.population j)⁻¹))
      ((q * m.susceptibility i) • ∑ j, m.contact i j • ((m.population j)⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (ι ⊕ ι) ⊕ ι => ℝ)
          (Sum.inl (Sum.inr j)))) x₀ := fun i =>
    (HasFDerivAt.fun_sum fun j _ => ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inr j))
      x₀).mul_const (m.population j)⁻¹).const_mul (m.contact i j)).const_mul _
  have hB : ∀ i (w : ι → ℝ), ∑ j, m.infectionRate q S i j * w j =
      S i * (q * m.susceptibility i * ∑ j, m.contact i j * ((m.population j)⁻¹ * w j)) := by
    intro i w
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Model.infectionRate]
    ring
  rw [hasFDerivAt_pi']
  rintro ((i | i) | i)
  · have h := ((hlam i).mul (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr i) x₀)).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inl i)) x₀).const_mul m.latentRate)
    convert h using 1
    · funext x
      simp [Model.field, Model.forceOfInfection, div_eq_mul_inv]
    · ext v
      simp [Model.jacobian, Model.newInfectionMatrix, Model.transitionMatrix, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, hx₀, diseaseFreeState, Matrix.one_apply, hB]
      ring
  · have h := ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inl i)) x₀).const_mul
      m.latentRate).sub ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inr i)) x₀).mul_const
        (m.infectiousDuration i)⁻¹)
    convert h using 1
    · funext x
      simp [Model.field, div_eq_mul_inv]
    · ext v
      simp [Model.jacobian, Model.newInfectionMatrix, Model.transitionMatrix, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.one_apply, diagonal_apply]
      ring
  · have h := ((hlam i).mul (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr i) x₀)).neg
    convert h using 1
    · funext x
      simp [Model.field, Model.forceOfInfection, div_eq_mul_inv]
    · ext v
      simp [Model.jacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx₀,
        diseaseFreeState, hB]

/-! ### The next-generation matrix -/

/-- The defining entry formula of the next-generation matrix. -/
lemma Model.nextGenerationMatrix_apply (q : ℝ) (i j : ι) :
    m.nextGenerationMatrix q i j = q * m.susceptibility i * m.contact i j *
      (m.population i / m.population j) * m.infectiousDuration j := rfl

/-- Under contact reciprocity (`Nᵢ cᵢⱼ = Nⱼ cⱼᵢ`) and nonzero populations,
`Kᵢⱼ = q σᵢ cⱼᵢ Dⱼ`: a group-`j` infective meets group `i` at rate `cⱼᵢ`. With
`q σᵢ = τ` and `Dⱼ = 1 / g`, this is the next-generation entry
`Mᵢⱼ = (τ / g) cⱼᵢ` of Eames et al. (2012), Methods, “Dynamic Disease Model”. -/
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

/-- The next-generation matrix is entrywise nonnegative for nonnegative transmissibility `q` and
admissible model data. -/
lemma Model.nextGenerationMatrix_nonneg {q : ℝ} (hq : 0 ≤ q) (hm : m.IsAdmissible) (i j : ι) :
    0 ≤ m.nextGenerationMatrix q i j := by
  rcases hm with ⟨hN, hC, hσ, hD, -⟩
  simp only [Model.nextGenerationMatrix]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hq (hσ i)) (hC i j))
      (div_nonneg (hN i).le (hN j).le))
    (hD j).le

/-- `K(q) = q K(1)`: the next-generation matrix is linear in transmissibility. -/
lemma Model.nextGenerationMatrix_smul (q : ℝ) :
    m.nextGenerationMatrix q = q • m.nextGenerationMatrix 1 := by
  ext i j
  simp [Model.nextGenerationMatrix]
  ring

/-- **Pre-existing immunity scales the susceptible rows.** If every population `Nᵢ` is nonzero,
then replacing susceptibility `σᵢ` by `σᵢ (1 - πᵢ)` for an immune fraction `πᵢ` gives the same
next-generation matrix as multiplying row `i` by `(1 - πᵢ) Nᵢ / Nᵢ`. -/
lemma Model.nextGenerationMatrix_preexistingImmunity [Fintype ι] [DecidableEq ι]
    (hN : ∀ i, m.population i ≠ 0) (q : ℝ) (π : ι → ℝ) :
    diagonal (fun i => (1 - π i) * m.population i / m.population i) *
        m.nextGenerationMatrix q =
      ({ m with susceptibility := fun i => m.susceptibility i * (1 - π i) }).nextGenerationMatrix
        q := by
  ext i j
  simp only [diagonal_mul, Model.nextGenerationMatrix]
  field_simp [hN i]

/-- If every group has susceptibility `σ` and infectious duration `D`, and every population `Nᵢ`
is nonzero, then `K = diag(N) (q σ D C) diag(N)⁻¹`; hence `K` is similar to the scalar multiple
`q σ D C` of the contact matrix `C`. -/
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

/-- At the disease-free equilibrium, `B diag(D) = K`, where `B = infectionRate q N` has entries
`q σᵢ cᵢⱼ Nᵢ / Nⱼ`. -/
lemma Model.infectionRate_population_mul_diagonal [Fintype ι] [DecidableEq ι] (q : ℝ) :
    m.infectionRate q m.population * diagonal m.infectiousDuration = m.nextGenerationMatrix q := by
  ext i j
  simp [Model.infectionRate, Model.nextGenerationMatrix, mul_diagonal]

/-- **Susceptible numbers scale the rows of the new-infection rates.** If every population `Nᵢ`
is nonzero, then for every transmissibility `q` and susceptible numbers `S`,
`infectionRate q S = diag(S / N) (infectionRate q N)`: row `i` of the new-infection rates at the
disease-free equilibrium is multiplied by `Sᵢ / Nᵢ`. -/
lemma Model.infectionRate_eq_diagonal_mul [Fintype ι] [DecidableEq ι]
    (hN : ∀ i, m.population i ≠ 0) (q : ℝ) (S : ι → ℝ) :
    m.infectionRate q S =
      diagonal (fun i => S i / m.population i) * m.infectionRate q m.population := by
  ext i j
  have := hN i
  simp only [diagonal_mul, Model.infectionRate]
  field_simp

/-- **Susceptible numbers scale the rows of `K`.** If every population `Nᵢ` is nonzero, then for
every transmissibility `q` and susceptible numbers `S`, `B diag(D) = diag(S / N) K`, where
`B = infectionRate q S` has entries `q σᵢ cᵢⱼ Sᵢ / Nⱼ`. -/
lemma Model.infectionRate_mul_diagonal [Fintype ι] [DecidableEq ι]
    (hN : ∀ i, m.population i ≠ 0) (q : ℝ) (S : ι → ℝ) :
    m.infectionRate q S * diagonal m.infectiousDuration =
      diagonal (fun i => S i / m.population i) * m.nextGenerationMatrix q := by
  rw [m.infectionRate_eq_diagonal_mul hN, Matrix.mul_assoc,
    m.infectionRate_population_mul_diagonal]

/-! ### The matrices `F` and `V` -/

/-- **`F` is nonnegative.** If `0 ≤ q`, the model data are admissible and every susceptible
number `Sᵢ` is nonnegative, then every entry of `newInfectionMatrix q S` is nonnegative. -/
theorem Model.newInfectionMatrix_nonneg {q : ℝ} (hq : 0 ≤ q) (hm : m.IsAdmissible)
    {S : ι → ℝ} (hS : ∀ i, 0 ≤ S i) (a b : ι ⊕ ι) : 0 ≤ m.newInfectionMatrix q S a b := by
  rcases hm with ⟨hN, hC, hσ, -, -⟩
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [Model.newInfectionMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, le_refl]
  exact mul_nonneg (mul_nonneg (mul_nonneg hq (hσ i)) (hC i j)) (div_nonneg (hS i) (hN j).le)

/-- **`V` is a nonsingular M-matrix.** If the latent rate `ν` and every infectious duration `Dᵢ`
are positive, then `transitionMatrix` is a nonsingular M-matrix. -/
theorem Model.transitionMatrix_isNonsingularMMatrix [Fintype ι] [DecidableEq ι]
    (hν : 0 < m.latentRate) (hD : ∀ i, 0 < m.infectiousDuration i) :
    m.transitionMatrix.IsNonsingularMMatrix := by
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
      simp [Model.transitionMatrix, Matrix.one_apply_ne hij']
    · simp [Model.transitionMatrix]
    · by_cases h : i = j
      · subst h
        simp [Model.transitionMatrix, hν.le]
      · simp [Model.transitionMatrix, Matrix.one_apply_ne h]
    · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
      simp [Model.transitionMatrix, diagonal_apply_ne _ hij']
  · rw [Model.transitionMatrix, fromBlocks_neg, neg_zero, neg_neg, ← neg_smul]
    exact isHurwitz_fromBlocks_zero₁₂_iff.2 ⟨isHurwitz_smul_one (neg_lt_zero.2 hν),
      (isNonsingularMMatrix_diagonal fun i => inv_pos.2 (hD i)).2⟩

/-- **The inverse of `V`.** If the latent rate `ν` and every infectious duration `Dᵢ` are
nonzero, then `V⁻¹ = [[ν⁻¹ 1, 0], [diag(D), diag(D)]]`. -/
theorem Model.transitionMatrix_inv [Fintype ι] [DecidableEq ι] (hν : m.latentRate ≠ 0)
    (hD : ∀ i, m.infectiousDuration i ≠ 0) :
    m.transitionMatrix⁻¹ = fromBlocks (m.latentRate⁻¹ • 1) 0 (diagonal m.infectiousDuration)
      (diagonal m.infectiousDuration) := by
  refine Matrix.inv_eq_right_inv ?_
  have hdiag : diagonal (fun i => (m.infectiousDuration i)⁻¹) * diagonal m.infectiousDuration =
      1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hD i)
  rw [Model.transitionMatrix, fromBlocks_multiply, ← fromBlocks_one, hdiag]
  simp [smul_smul, hν]

/-- **The next-generation matrix of the SEIR model.** If the latent rate `ν` and every infectious
duration `Dᵢ` are nonzero, then for every transmissibility `q` and susceptible numbers `S`,
`F V⁻¹ = [[B diag(D), B diag(D)], [0, 0]]` with `F = newInfectionMatrix q S`,
`V = transitionMatrix` and `B = infectionRate q S`. -/
theorem Model.newInfectionMatrix_mul_inv_transitionMatrix [Fintype ι] [DecidableEq ι]
    (hν : m.latentRate ≠ 0) (hD : ∀ i, m.infectiousDuration i ≠ 0) (q : ℝ) (S : ι → ℝ) :
    m.newInfectionMatrix q S * m.transitionMatrix⁻¹ =
      fromBlocks (m.infectionRate q S * diagonal m.infectiousDuration)
        (m.infectionRate q S * diagonal m.infectiousDuration) 0 0 := by
  rw [m.transitionMatrix_inv hν hD, Model.newInfectionMatrix, fromBlocks_multiply]
  simp

/-- **`R₀` at susceptible numbers `S`.** If the latent rate `ν` and every infectious duration
`Dᵢ` are nonzero, then `ρ(F V⁻¹) = ρ(B diag(D))` with `F = newInfectionMatrix q S`,
`V = transitionMatrix` and `B = infectionRate q S`. -/
theorem Model.R0_newInfectionMatrix [Fintype ι] [DecidableEq ι] (hν : m.latentRate ≠ 0)
    (hD : ∀ i, m.infectiousDuration i ≠ 0) (q : ℝ) (S : ι → ℝ) :
    R0 (m.newInfectionMatrix q S) m.transitionMatrix =
      (spectralRadius ℂ ((m.infectionRate q S * diagonal m.infectiousDuration).map
        (algebraMap ℝ ℂ))).toReal := by
  rw [R0, m.newInfectionMatrix_mul_inv_transitionMatrix hν hD, spectralRadius_fromBlocks_self_zero]

/-- **`R₀ = ρ(K)`.** If the latent rate `ν` and every infectious duration `Dᵢ` are nonzero, the
basic reproduction number `ρ(F V⁻¹)` is the spectral radius of the next-generation matrix `K`. -/
theorem Model.reproductionNumber_eq_spectralRadius [Fintype ι] [DecidableEq ι]
    (hν : m.latentRate ≠ 0) (hD : ∀ i, m.infectiousDuration i ≠ 0) (q : ℝ) :
    m.reproductionNumber q =
      (spectralRadius ℂ ((m.nextGenerationMatrix q).map (algebraMap ℝ ℂ))).toReal := by
  rw [Model.reproductionNumber, m.R0_newInfectionMatrix hν hD,
    m.infectionRate_population_mul_diagonal]

/-! ### Thresholds -/

/-- **The threshold at the disease-free equilibrium.** If `0 ≤ q` and the model data are
admissible (so that `F ≥ 0` and `V` is a nonsingular M-matrix), then `F - V` (the block of the
Jacobian at `(N, 0, 0)` on the infected compartments, `F = newInfectionMatrix q N`,
`V = transitionMatrix`) is Hurwitz iff `R₀ < 1`. -/
theorem Model.isHurwitz_sub_iff_reproductionNumber_lt_one [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : 0 ≤ q) (hm : m.IsAdmissible) :
    (m.newInfectionMatrix q m.population - m.transitionMatrix).IsHurwitz ↔
      m.reproductionNumber q < 1 :=
  isHurwitz_sub_iff_R0_lt_one (m.newInfectionMatrix_nonneg hq hm fun i => (hm.1 i).le)
    (m.transitionMatrix_isNonsingularMMatrix hm.2.2.2.2 hm.2.2.2.1)

/-- **The threshold at susceptible numbers `S`.** If `0 ≤ q`, the model data are admissible and
every susceptible number `Sᵢ` is nonnegative (so that `F ≥ 0` and `V` is a nonsingular M-matrix),
then `F - V` (the block of the Jacobian at `(S, 0, 0)` on the infected compartments,
`F = newInfectionMatrix q S`, `V = transitionMatrix`) is Hurwitz iff `ρ(diag(S / N) K) < 1`. -/
theorem Model.isHurwitz_sub_iff_spectralRadius_lt_one [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : 0 ≤ q) (hm : m.IsAdmissible) {S : ι → ℝ} (hS : ∀ i, 0 ≤ S i) :
    (m.newInfectionMatrix q S - m.transitionMatrix).IsHurwitz ↔
      (spectralRadius ℂ ((diagonal (fun i => S i / m.population i) *
        m.nextGenerationMatrix q).map (algebraMap ℝ ℂ))).toReal < 1 := by
  rw [isHurwitz_sub_iff_R0_lt_one (m.newInfectionMatrix_nonneg hq hm hS)
      (m.transitionMatrix_isNonsingularMMatrix hm.2.2.2.2 hm.2.2.2.1),
    m.R0_newInfectionMatrix hm.2.2.2.2.ne' (fun i => (hm.2.2.2.1 i).ne') q S,
    m.infectionRate_mul_diagonal fun i => (hm.1 i).ne']

/-! ### Consequences -/

/-- **`R₀` is linear in transmissibility.** For `0 ≤ q`, `R₀(q) = q R₀(1)`. -/
theorem Model.reproductionNumber_eq_mul [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q) :
    m.reproductionNumber q = q * m.reproductionNumber 1 := by
  have hF : m.newInfectionMatrix q m.population = q • m.newInfectionMatrix 1 m.population := by
    have hB : m.infectionRate q m.population = q • m.infectionRate 1 m.population := by
      ext i j
      simp only [Model.infectionRate, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Model.newInfectionMatrix, Model.newInfectionMatrix, hB, fromBlocks_smul, smul_zero]
  rw [Model.reproductionNumber, Model.reproductionNumber, R0, R0, hF, smul_mul_assoc,
    spectralRadius_smul_map, ENNReal.toReal_mul]
  simp [abs_of_nonneg hq]

/-- **`R₀` is linear in contact intensity.** If `0 ≤ q` and `0 ≤ s`, multiplying every contact
rate by `s` multiplies the reproduction number by `s`. The common latent rate `ν` is unchanged and
does not enter this scaling. -/
theorem Model.reproductionNumber_smul_contact [Fintype ι] [DecidableEq ι] {q s : ℝ}
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    ({ m with contact := s • m.contact }).reproductionNumber q = s * m.reproductionNumber q := by
  have hF : ({ m with contact := s • m.contact }).newInfectionMatrix q m.population =
      m.newInfectionMatrix (s * q) m.population := by
    have hB : ({ m with contact := s • m.contact }).infectionRate q m.population =
        m.infectionRate (s * q) m.population := by
      ext i j
      simp only [Model.infectionRate, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Model.newInfectionMatrix, Model.newInfectionMatrix, hB]
  calc
    ({ m with contact := s • m.contact }).reproductionNumber q =
        m.reproductionNumber (s * q) := by
      unfold Model.reproductionNumber
      rw [hF]
      rfl
    _ = (s * q) * m.reproductionNumber 1 :=
      m.reproductionNumber_eq_mul (mul_nonneg hs hq)
    _ = s * (q * m.reproductionNumber 1) := by ring
    _ = s * m.reproductionNumber q := by rw [m.reproductionNumber_eq_mul hq]

/-- **`R₀` for uniform susceptibility and infectious duration.** If the latent rate `ν` is
nonzero, every population `Nᵢ` is nonzero, every group has susceptibility `σ` and infectious
duration `D`, and `0 ≤ q`, `0 ≤ σ` and `0 < D`, then `R₀ = q σ D ρ(C)` for the contact matrix
`C`. -/
theorem Model.reproductionNumber_uniform [Fintype ι] [DecidableEq ι] (hν : m.latentRate ≠ 0)
    (hN : ∀ i, m.population i ≠ 0) {q σ D : ℝ} (hσ : m.susceptibility = fun _ => σ)
    (hD : m.infectiousDuration = fun _ => D) (hq : 0 ≤ q) (hσ0 : 0 ≤ σ) (hD0 : 0 < D) :
    m.reproductionNumber q =
      q * σ * D * (spectralRadius ℂ (m.contact.map (algebraMap ℝ ℂ))).toReal := by
  have hP : IsUnit (diagonal m.population) :=
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => isUnit_iff_ne_zero.2 (hN i))
  rw [m.reproductionNumber_eq_spectralRadius hν (fun i => by simp [hD, hD0.ne']),
    m.nextGenerationMatrix_uniform q σ D hN hσ hD, spectralRadius_conj hP,
    spectralRadius_smul_map, ENNReal.toReal_mul]
  simp [abs_of_nonneg hq, abs_of_nonneg hσ0, abs_of_nonneg hD0.le]

/-! ### The page result -/

/-- **Age-structured force of infection and next-generation matrix.** Let `0 ≤ q`, let the model
data be admissible (`Nᵢ > 0`, `cᵢⱼ ≥ 0`, `σᵢ ≥ 0`, `Dᵢ > 0`, `ν > 0`) and reciprocal
(`Nᵢ cᵢⱼ = Nⱼ cⱼᵢ`), and consider the SEIR field `field q` with force of infection
`λᵢ = q σᵢ ∑ j, cᵢⱼ Iⱼ / Nⱼ`. Write `F = newInfectionMatrix q N`, `V = transitionMatrix` and
`K = nextGenerationMatrix q`. Then:

* the disease-free equilibrium `(N, 0, 0)` is an equilibrium, at which the Jacobian of the field
  is `jacobian q N`, whose block on the infected compartments is `F - V`;
* `F` is entrywise nonnegative, `V` is a nonsingular M-matrix, and `F V⁻¹ = [[K, K], [0, 0]]`;
* `R₀ = ρ(F V⁻¹) = ρ(K)`, and `F - V` is Hurwitz iff `R₀ < 1`;
* `Kᵢⱼ = q σᵢ cⱼᵢ Dⱼ`;
* at every disease-free state `(S, 0, 0)` with `Sᵢ ≥ 0`, the field vanishes, its Jacobian is
  `jacobian q S`, whose block on the infected compartments is `F_S - V` for
  `F_S = newInfectionMatrix q S`, `F_S V⁻¹ = [[diag(S / N) K, diag(S / N) K], [0, 0]]`, and
  `F_S - V` is Hurwitz iff `ρ(diag(S / N) K) < 1`;
* `R₀(q) = q R₀(1)`;
* for pre-existing immune fractions `πᵢ`, replacing `σᵢ` by `σᵢ (1 - πᵢ)` is the same as
  scaling row `i` of `K` by `(1 - πᵢ) Nᵢ / Nᵢ`;
* multiplying every contact rate by `s ≥ 0` multiplies `R₀` by `s`; the common latent rate `ν` does
  not enter the next-generation matrix;
* if every group has susceptibility `σ` and infectious duration `D`, then `R₀ = q σ D ρ(C)` for
  the contact matrix `C`.

Sources: Eames et al. (2012), Methods, “Dynamic Disease Model”; Baguelin et al. (2013), Methods,
“Transmission Model”, “Epidemiological Model” and Eq. (4); van den Driessche--Watmough (2002),
Lemma 1 and Theorem 2. -/
theorem age_structured_force_of_infection_and_next_generation_matrix [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : 0 ≤ q) (hm : m.IsAdmissible) (hrec : m.IsReciprocal) :
    m.field q m.dfe = 0 ∧
    HasFDerivAt (m.field q)
      (LinearMap.toContinuousLinearMap (toLin' (m.jacobian q m.population))) m.dfe ∧
    (∀ a b, 0 ≤ m.newInfectionMatrix q m.population a b) ∧
    m.transitionMatrix.IsNonsingularMMatrix ∧
    m.newInfectionMatrix q m.population * m.transitionMatrix⁻¹ =
      fromBlocks (m.nextGenerationMatrix q) (m.nextGenerationMatrix q) 0 0 ∧
    m.reproductionNumber q =
      (spectralRadius ℂ ((m.nextGenerationMatrix q).map (algebraMap ℝ ℂ))).toReal ∧
    ((m.newInfectionMatrix q m.population - m.transitionMatrix).IsHurwitz ↔
      m.reproductionNumber q < 1) ∧
    (∀ i j, m.nextGenerationMatrix q i j =
      q * m.susceptibility i * m.contact j i * m.infectiousDuration j) ∧
    (∀ S : ι → ℝ, (∀ i, 0 ≤ S i) →
      m.field q (diseaseFreeState S) = 0 ∧
      HasFDerivAt (m.field q) (LinearMap.toContinuousLinearMap (toLin' (m.jacobian q S)))
        (diseaseFreeState S) ∧
      m.newInfectionMatrix q S * m.transitionMatrix⁻¹ =
        fromBlocks (diagonal (fun i => S i / m.population i) * m.nextGenerationMatrix q)
          (diagonal (fun i => S i / m.population i) * m.nextGenerationMatrix q) 0 0 ∧
      ((m.newInfectionMatrix q S - m.transitionMatrix).IsHurwitz ↔
        (spectralRadius ℂ ((diagonal (fun i => S i / m.population i) *
          m.nextGenerationMatrix q).map (algebraMap ℝ ℂ))).toReal < 1)) ∧
    m.reproductionNumber q = q * m.reproductionNumber 1 ∧
    (∀ π : ι → ℝ,
      diagonal (fun i => (1 - π i) * m.population i / m.population i) *
          m.nextGenerationMatrix q =
        ({ m with susceptibility := fun i => m.susceptibility i * (1 - π i) }).nextGenerationMatrix
          q) ∧
    (∀ s : ℝ, 0 ≤ s →
      ({ m with contact := s • m.contact }).reproductionNumber q = s * m.reproductionNumber q) ∧
    ∀ σ D : ℝ, m.susceptibility = (fun _ => σ) → m.infectiousDuration = (fun _ => D) →
      m.reproductionNumber q =
        q * σ * D * (spectralRadius ℂ (m.contact.map (algebraMap ℝ ℂ))).toReal := by
  have hN : ∀ i, m.population i ≠ 0 := fun i => (hm.1 i).ne'
  have hν : m.latentRate ≠ 0 := hm.2.2.2.2.ne'
  have hD : ∀ i, m.infectiousDuration i ≠ 0 := fun i => (hm.2.2.2.1 i).ne'
  refine ⟨m.field_diseaseFreeState q _, m.hasFDerivAt_field_diseaseFreeState q _,
    m.newInfectionMatrix_nonneg hq hm fun i => (hm.1 i).le,
    m.transitionMatrix_isNonsingularMMatrix hm.2.2.2.2 hm.2.2.2.1, ?_,
    m.reproductionNumber_eq_spectralRadius hν hD q,
    m.isHurwitz_sub_iff_reproductionNumber_lt_one hq hm,
    fun i j => m.nextGenerationMatrix_eq_of_reciprocal hN hrec q i j,
    fun S hS => ⟨m.field_diseaseFreeState q S, m.hasFDerivAt_field_diseaseFreeState q S, ?_,
      m.isHurwitz_sub_iff_spectralRadius_lt_one hq hm hS⟩,
    m.reproductionNumber_eq_mul hq, m.nextGenerationMatrix_preexistingImmunity hN q,
    fun s hs => m.reproductionNumber_smul_contact hq hs, fun σ D hσ hDc => ?_⟩
  · rw [m.newInfectionMatrix_mul_inv_transitionMatrix hν hD,
      m.infectionRate_population_mul_diagonal]
  · rw [m.newInfectionMatrix_mul_inv_transitionMatrix hν hD, m.infectionRate_mul_diagonal hN]
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Model.reproductionNumber, R0, spectrum.SpectralRadius.of_subsingleton]
    · have hσ0 : 0 ≤ σ := by simpa [hσ] using hm.2.2.1 i
      have hD0 : 0 < D := by simpa [hDc] using hm.2.2.2.1 i
      exact m.reproductionNumber_uniform hν hN hσ hDc hq hσ0 hD0

end Domains.Biology.Epidemiology.AgeStructuredContactMatrix
