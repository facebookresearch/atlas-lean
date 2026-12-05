/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultigroupHIVPrEP

/-!
# Tests for the multigroup HIV model with PrEP

Concrete checks of `Domains.Biology.Epidemiology.MultigroupHIVPrEP`:

* two groups with recruitment rates `(2, 3)`, natural death rate `5`, disease-induced death rates
  `(7, 11)`, PrEP fractions `(1/2, 1/3)` and transmission matrix `[[13, 17], [19, 23]]`, at the
  state with infected `(29, 31)` and susceptibles `(37, 41)`: group sizes, total population,
  prevalences, every entry of the field and of the limiting field, the disease-free equilibrium,
  `F`, `V` and entries of every block of the Jacobian at the disease-free equilibrium;
* the prevalence of an empty group is `0`;
* the four-group network matrix with distinct parameters, entry by entry;
* membership in `Ω` and `Ω*`, including the boundary state `𝓔₀`, with one state failing each
  condition;
* one group with `ℝ_c = 3`, one with `ℝ_c = 1/2` and one without disease-induced death with
  `ℝ_c = 3/4`, with Theorem 2.2 and Theorem B.1 instantiated.
-/

@[expose] public section

open Matrix

namespace DomainsTest.Biology.Epidemiology.MultigroupHIVPrEP

open Domains.Biology.Epidemiology.MultigroupHIVPrEP

/-- **Two-group test parameters.** Recruitment rates `(2, 3)`, natural death rate `5`,
disease-induced death rates `(7, 11)`, PrEP fractions `(1/2, 1/3)` and transmission matrix
`[[13, 17], [19, 23]]`. -/
noncomputable def P₀ : Params (Fin 2) where
  recruit := ![2, 3]
  mu := 5
  delta := ![7, 11]
  prep := ![1 / 2, 1 / 3]
  contact := !![13, 17; 19, 23]

/-- **Test state.** Infected `(29, 31)` and susceptibles `(37, 41)`. -/
noncomputable def x₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![29, 31] ![37, 41]

example : groupSize x₀ 0 = 66 := by norm_num [groupSize, x₀]

example : groupSize x₀ 1 = 72 := by norm_num [groupSize, x₀]

example : totalPop x₀ = 138 := by norm_num [totalPop, groupSize, x₀, Fin.sum_univ_two]

example : prevalence x₀ 0 = 29 / 66 := by norm_num [prevalence, groupSize, x₀]

example : prevalence x₀ 1 = 31 / 72 := by norm_num [prevalence, groupSize, x₀]

example : prevalence (0 : Fin 2 ⊕ Fin 2 → ℝ) 0 = 0 := by simp [prevalence]

example : field P₀ x₀ (Sum.inl 0) = -169355 / 1584 := by
  norm_num [field, fieldOf, P₀, x₀, prevalence, groupSize, Fin.sum_univ_two]

example : field P₀ x₀ (Sum.inl 1) = 3407 / 1188 := by
  norm_num [field, fieldOf, P₀, x₀, prevalence, groupSize, Fin.sum_univ_two]

example : field P₀ x₀ (Sum.inr 0) = -671749 / 1584 := by
  norm_num [field, fieldOf, P₀, x₀, prevalence, groupSize, Fin.sum_univ_two]

example : field P₀ x₀ (Sum.inr 1) = -832631 / 1188 := by
  norm_num [field, fieldOf, P₀, x₀, prevalence, groupSize, Fin.sum_univ_two]

example : limitPrevalence P₀ x₀ 0 = 145 / 2 := by norm_num [limitPrevalence, P₀, x₀]

example : limitField P₀ x₀ (Sum.inl 0) = 400049 / 12 := by
  norm_num [limitField, fieldOf, P₀, x₀, limitPrevalence, Fin.sum_univ_two]

example : limitField P₀ x₀ (Sum.inl 1) = 626731 / 9 := by
  norm_num [limitField, fieldOf, P₀, x₀, limitPrevalence, Fin.sum_univ_two]

example : limitField P₀ x₀ (Sum.inr 0) = -406421 / 12 := by
  norm_num [limitField, fieldOf, P₀, x₀, limitPrevalence, Fin.sum_univ_two]

example : limitField P₀ x₀ (Sum.inr 1) = -633013 / 9 := by
  norm_num [limitField, fieldOf, P₀, x₀, limitPrevalence, Fin.sum_univ_two]

example : dfe P₀ (Sum.inl 1) = 0 ∧ dfe P₀ (Sum.inr 0) = 2 / 5 ∧ dfe P₀ (Sum.inr 1) = 3 / 5 := by
  norm_num [dfe, P₀]

example : ngmF P₀ 0 0 = 13 / 2 ∧ ngmF P₀ 0 1 = 17 / 3 ∧ ngmF P₀ 1 0 = 19 ∧
    ngmF P₀ 1 1 = 46 / 3 := by
  norm_num [ngmF, P₀]

example : ngmV P₀ 0 0 = 12 ∧ ngmV P₀ 0 1 = 0 ∧ ngmV P₀ 1 1 = 16 := by
  norm_num [ngmV, P₀]

example : jacobianDFE P₀ (Sum.inl 0) (Sum.inl 0) = -11 / 2 ∧
    jacobianDFE P₀ (Sum.inl 0) (Sum.inl 1) = 17 / 3 ∧
    jacobianDFE P₀ (Sum.inl 1) (Sum.inr 0) = 0 ∧
    jacobianDFE P₀ (Sum.inl 0) (Sum.inr 0) = 0 ∧
    jacobianDFE P₀ (Sum.inr 1) (Sum.inl 0) = -19 ∧
    jacobianDFE P₀ (Sum.inr 0) (Sum.inr 0) = -5 ∧
    jacobianDFE P₀ (Sum.inr 0) (Sum.inr 1) = 0 := by
  norm_num [jacobianDFE, ngmF, ngmV, P₀]

example : sourceContact ![2, 3, 5, 7] (1 / 2) (1 / 3) (1 / 4) (1 / 5) (1 / 6) 11 13 17 =
    !![11, 26 / 3, 13 / 3, 0; 51 / 4, 0, 0, 153 / 4; 17, 0, 0, 68; 0, 91 / 6, 455 / 6, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sourceContact]

/-- **A state of `Ω*`.** Infected `(1/10, 1/5)` and susceptibles `(1/5, 3/10)`. -/
noncomputable def y₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 10, 1 / 5] ![1 / 5, 3 / 10]

example : OmegaStar P₀ y₀ := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun j => ?_⟩
  · rcases i with i | i <;> fin_cases i <;> norm_num [y₀]
  · norm_num [totalPop, groupSize, y₀, P₀, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [y₀, P₀]

example : ¬ Omega P₀ (Sum.elim ![-1, 0] ![0, 0]) := fun h => by
  have := h.1 (Sum.inl 0)
  norm_num at this

example : ¬ Omega P₀ (Sum.elim ![1, 0] ![0, 1 / 10]) := fun h => by
  have := h.2
  norm_num [totalPop, groupSize, P₀, Fin.sum_univ_two] at this

example : Omega P₀ (Sum.elim ![0, 0] ![1 / 2, 1 / 10]) ∧
    ¬ OmegaStar P₀ (Sum.elim ![0, 0] ![1 / 2, 1 / 10]) := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun h => ?_⟩
  · rcases i with i | i <;> fin_cases i <;> norm_num
  · norm_num [totalPop, groupSize, P₀, Fin.sum_univ_two]
  · have := h.2 0
    norm_num [P₀] at this

example : OmegaStar P₀ (dfe P₀) := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun j => ?_⟩
  · rcases i with i | i <;> fin_cases i <;> norm_num [dfe, P₀]
  · norm_num [totalPop, groupSize, dfe, P₀, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [dfe, P₀]

example : ¬ OmegaStar P₀ (Sum.elim ![0, 0] ![1 / 10, 7 / 10]) := fun h => by
  have := h.2 1
  norm_num [P₀] at this

/-- **One group above the threshold.** Recruitment `2`, natural death rate `1`, disease-induced
death rate `1/2`, PrEP fraction `1/4` and transmission rate `6`. -/
noncomputable def P₁ : Params (Fin 1) where
  recruit := ![2]
  mu := 1
  delta := ![1 / 2]
  prep := ![1 / 4]
  contact := !![6]

/-- **One group below the threshold.** As `P₁` but with transmission rate `1`. -/
noncomputable def P₂ : Params (Fin 1) := { P₁ with contact := !![1] }

/-- **One group without disease-induced death.** As `P₂` but with disease-induced death rate
`0`. -/
noncomputable def P₃ : Params (Fin 1) := { P₂ with delta := ![0] }

/-- **`ℝ_c = 3` for `P₁`.** -/
theorem controlReproductionNumber_P₁ : controlReproductionNumber P₁ = 3 := by
  have hF : ngmF P₁ = (9 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmF, P₁]
  have hV : ngmV P₁ = (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmV, P₁]
  rw [controlReproductionNumber, hF, hV,
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (by norm_num)
      (by norm_num)]
  norm_num

/-- **`ℝ_c = 1/2` for `P₂`.** -/
theorem controlReproductionNumber_P₂ : controlReproductionNumber P₂ = 1 / 2 := by
  have hF : ngmF P₂ = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmF, P₂, P₁]
  have hV : ngmV P₂ = (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmV, P₂, P₁]
  rw [controlReproductionNumber, hF, hV,
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (by norm_num)
      (by norm_num)]
  norm_num

/-- **`ℝ_c = 3/4` for `P₃`.** -/
theorem controlReproductionNumber_P₃ : controlReproductionNumber P₃ = 3 / 4 := by
  have hF : ngmF P₃ = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmF, P₃, P₂, P₁]
  have hV : ngmV P₃ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [ngmV, P₃, P₂, P₁]
  rw [controlReproductionNumber, hF, hV,
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (by norm_num)
      (by norm_num)]
  norm_num

example : field P₁ (dfe P₁) = 0 := field_dfe P₁ (by norm_num [P₁])

example : ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Fin 1 ⊕ Fin 1 → ℝ, ‖x₀ - dfe P₂‖ < δ →
    (∃ x : ℝ → Fin 1 ⊕ Fin 1 → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field P₂ (x t)) t) ∧
    ∀ x : ℝ → Fin 1 ⊕ Fin 1 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field P₂ (x t)) t) → x 0 = x₀ →
      ∀ t, 0 ≤ t → ‖x t - dfe P₂‖ ≤ C * Real.exp (-(α * t)) * ‖x₀ - dfe P₂‖ :=
  dfe_stable (by norm_num [P₂, P₁]) (fun j => by fin_cases j; norm_num [P₂, P₁])
    (fun j => by fin_cases j; norm_num [P₂, P₁])
    (fun j m => by fin_cases j; fin_cases m; norm_num [P₂, P₁])
    (fun j => by fin_cases j; norm_num [P₂, P₁]) (by rw [controlReproductionNumber_P₂]; norm_num)

example : ∃ μ ∈ spectrum ℂ ((jacobianDFE P₁).map (algebraMap ℝ ℂ)), 0 < μ.re :=
  exists_re_pos_jacobianDFE (by norm_num [P₁]) (fun j => by fin_cases j; norm_num [P₁])
    (fun j => by fin_cases j; norm_num [P₁]) (fun j m => by fin_cases j; fin_cases m; norm_num [P₁])
    (fun j => by fin_cases j; norm_num [P₁]) (by rw [controlReproductionNumber_P₁]; norm_num)

example : ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin 1 ⊕ Fin 1 → ℝ, (∀ i, 0 ≤ x₀ i) ∧
    ‖x₀ - dfe P₁‖ < δ ∧ ∀ x : ℝ → Fin 1 ⊕ Fin 1 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (field P₁ (x t)) t) → x 0 = x₀ →
        ∃ t, 0 ≤ t ∧ ρ ≤ ‖x t - dfe P₁‖ :=
  dfe_unstable (by norm_num [P₁]) (fun j => by fin_cases j; norm_num [P₁])
    (fun j => by fin_cases j; norm_num [P₁]) (fun j m => by fin_cases j; fin_cases m; norm_num [P₁])
    (fun j => by fin_cases j; norm_num [P₁])
    (fun i j => by fin_cases i; fin_cases j; exact Relation.ReflTransGen.refl)
    (by rw [controlReproductionNumber_P₁]; norm_num)

example : ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ ∀ x : ℝ → Fin 1 ⊕ Fin 1 → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt x (limitField P₃ (x t)) t) → OmegaStar P₃ (x 0) →
    ∀ t, 0 ≤ t → OmegaStar P₃ (x t) ∧
      ‖x t - dfe P₃‖ ≤ K * Real.exp (-(β * t)) * ‖x 0 - dfe P₃‖ :=
  limit_globalExpStable (by norm_num [P₃, P₂, P₁])
    (fun j => by fin_cases j; norm_num [P₃, P₂, P₁])
    (fun j => by fin_cases j; norm_num [P₃, P₂, P₁])
    (fun j m => by fin_cases j; fin_cases m; norm_num [P₃, P₂, P₁])
    (fun j => by fin_cases j; norm_num [P₃, P₂, P₁])
    (by rw [controlReproductionNumber_P₃]; norm_num)

end DomainsTest.Biology.Epidemiology.MultigroupHIVPrEP
