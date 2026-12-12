/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reproduction number with asymptomatic infection and travel restrictions

We define the infection and transfer matrices in coordinates `(L, I_t, I_nt, I_a)`.
For positive population, progression and recovery rates, nonnegative transmission, and
fractions and relative asymptomatic infectiousness in `[0, 1]`, we calculate the inverse
transfer matrix and the spectrum of the next-generation matrix. This gives the reproduction
number independently of the progression rate and the fraction allowed to travel, including
when the reproduction number is zero.

Source: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron and A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and containment
interventions", PLoS Medicine 4(1) (2007), e13, Methods, "The Model" and
"Reproductive Number R0", https://doi.org/10.1371/journal.pmed.0040013.
-/

@[expose] public section

namespace WantedExt.Biology.AsymptomaticTravelReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The new-infection matrix for susceptible population `S` and fixed population size `N`,
in infected coordinates `(L, I_t, I_nt, I_a)`. New infections enter `L` at rate
`β (I_t + I_nt + rβ I_a) S / N`; the disease-free equilibrium has `S = N`. -/
noncomputable def infectionMatrix (β rβ S N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, β * S / N, β * S / N, rβ * β * S / N;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The transfer matrix in coordinates `(L, I_t, I_nt, I_a)`. Latent cases progress at rate
`ε`, a fraction `pA` become asymptomatic, and a fraction `pT` of symptomatic cases may travel.
All three infectious classes recover at rate `μ`; there are no vital dynamics. -/
def transitionMatrix (ε μ pA pT : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ε, 0, 0, 0;
     -((1 - pA) * pT * ε), μ, 0, 0;
     -((1 - pA) * (1 - pT) * ε), 0, μ, 0;
     -(pA * ε), 0, 0, μ]

private theorem transitionMatrix_inv (ε μ pA pT : ℝ) (hε : ε ≠ 0) (hμ : μ ≠ 0) :
    (transitionMatrix ε μ pA pT)⁻¹ =
      !![1 / ε, 0, 0, 0;
         (1 - pA) * pT / μ, 1 / μ, 0, 0;
         (1 - pA) * (1 - pT) / μ, 0, 1 / μ, 0;
         pA / μ, 0, 0, 1 / μ] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transitionMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hε, hμ] <;>
    field_simp <;> ring

private theorem nextGenerationMatrix_eq (β ε μ pA pT rβ N : ℝ)
    (hN : N ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) :
    infectionMatrix β rβ N N * (transitionMatrix ε μ pA pT)⁻¹ =
      !![β / μ * (1 - pA + rβ * pA), β / μ, β / μ, rβ * β / μ;
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  rw [transitionMatrix_inv ε μ pA pT hε hμ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [infectionMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hN] <;> ring

private theorem firstRow_spectrum (a b c d : ℂ) :
    spectrum ℂ (!![a, b, c, d; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℂ) = {a, 0} := by
  have htri : (!![a, b, c, d; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℂ).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_of_isUpperTriangular _ htri]
  simp [Polynomial.IsRoot, Fin.prod_univ_succ, sub_eq_zero]

/-- The basic reproduction number of the within-city influenza model is
`R₀ = (β / μ) (1 - pA + rβ pA)`, independently of the latent progression rate `ε` and the
fraction `pT` of symptomatic cases allowed to travel. Here `R₀` is the spectral radius of
`F V⁻¹` at the disease-free equilibrium `S = N`.

The parameter domain has a positive fixed population size, nonnegative transmission, and
fractions and relative asymptomatic infectiousness in `[0, 1]`. Positive progression and recovery
rates express finite positive latent and infectious periods and ensure that `V` is invertible.

Source: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron and A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and containment
interventions", PLoS Medicine 4(1) (2007), e13, Methods, "The Model" and
"Reproductive Number R0", https://doi.org/10.1371/journal.pmed.0040013. -/
public theorem R0_eq (β ε μ pA pT rβ N : ℝ) (hN : 0 < N)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hμ : 0 < μ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpT : pT ∈ Set.Icc (0 : ℝ) 1)
    (hrβ : rβ ∈ Set.Icc (0 : ℝ) 1) :
    R0 (infectionMatrix β rβ N N) (transitionMatrix ε μ pA pT) =
      β / μ * (1 - pA + rβ * pA)
    := by
  rcases hpT with ⟨_, _⟩
  rw [R0, nextGenerationMatrix_eq β ε μ pA pT rβ N hN.ne' hε.ne' hμ.ne']
  have hs := firstRow_spectrum
    ((β / μ * (1 - pA + rβ * pA) : ℝ) : ℂ) ((β / μ : ℝ) : ℂ)
    ((β / μ : ℝ) : ℂ) ((rβ * β / μ : ℝ) : ℂ)
  have hmap : ((
      !![β / μ * (1 - pA + rβ * pA), β / μ, β / μ, rβ * β / μ;
         0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).map (algebraMap ℝ ℂ)) =
      !![((β / μ * (1 - pA + rβ * pA) : ℝ) : ℂ), ((β / μ : ℝ) : ℂ),
         ((β / μ : ℝ) : ℂ), ((rβ * β / μ : ℝ) : ℂ); 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmap, spectralRadius_eq_of_unital, hs, iSup_insert, iSup_singleton]
  have ha : 0 ≤ β / μ * (1 - pA + rβ * pA) :=
    mul_nonneg (div_nonneg hβ hμ.le) (add_nonneg (sub_nonneg.mpr hpA.2)
      (mul_nonneg hrβ.1 hpA.1))
  simp only [nnNorm_zero, ENNReal.coe_zero, max_eq_left (zero_le : (0 : ENNReal) ≤ _),
    ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

end WantedExt.Biology.AsymptomaticTravelReproductionNumberWanted
