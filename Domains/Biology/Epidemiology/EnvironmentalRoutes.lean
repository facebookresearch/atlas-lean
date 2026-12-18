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
# Direct and environmental transmission routes

The transfer matrix has a triangular system for host residence times and integrated
environmental load after a single exposure. The new-infection matrix has only one
nonzero row, so this column suffices to compute the whole spectral radius.

## References

* [J. K. K. Asamoah et al., *Global stability and cost-effectiveness analysis of COVID-19
  considering the impact of the environment: using data from Ghana* (§2, model (1),
  Eqs. (9)–(11))][asamoah2020environment].
-/

@[expose] public section

namespace WantedExt.Biology.DirectEnvironmentalReproductionWanted

open Filter Topology

/-- Recruitment, mortality, transmission, progression, recovery, waning, shedding and decay
parameters of Asamoah et al. (2020), model (1). The fractions are `γ` and `φ`. -/
structure Params where
  Λ : ℝ
  ω : ℝ
  α : ℝ
  β : ℝ
  η : ℝ
  β₁ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  γ : ℝ
  v₁ : ℝ
  v₂ : ℝ
  φ : ℝ
  ε : ℝ
  ρ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  τ₁ : ℝ

/-- Positive rates and infectiousness, with the branching fractions in `(0, 1)`. -/
def Admissible (P : Params) : Prop :=
  0 < P.Λ ∧ 0 < P.ω ∧ 0 < P.α ∧ 0 < P.β ∧ 0 < P.η ∧ 0 < P.β₁ ∧
    0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.γ ∧ P.γ < 1 ∧ 0 < P.v₁ ∧ 0 < P.v₂ ∧
    0 < P.φ ∧ P.φ < 1 ∧ 0 < P.ε ∧ 0 < P.ρ ∧ 0 < P.m₁ ∧ 0 < P.m₂ ∧ 0 < P.τ₁

namespace Params

/-- Total exit rate from the exposed class. -/
noncomputable def T₁ (P : Params) : ℝ := P.k₁ * P.γ + P.k₂ * (1 - P.γ) + P.ω

/-- Progression rate from exposed to asymptomatic hosts. -/
noncomputable def X₁ (P : Params) : ℝ := P.k₂ * (1 - P.γ)

/-- Total exit rate from the asymptomatic class. -/
noncomputable def C₁ (P : Params) : ℝ := P.ω + P.v₁ * P.φ + P.v₂ * (1 - P.φ)

/-- Total exit rate from the symptomatic class. -/
noncomputable def Y₁ (P : Params) : ℝ := P.α + P.ε + P.ω

/-- Product of the progression rates along `E → A → I`. -/
noncomputable def Q₁ (P : Params) : ℝ := P.X₁ * P.v₁ * P.φ

/-- Model (1), in coordinate order `(S, E, A, I, R, V)`:
$\dot S = \Lambda - \omega S - \beta(I + \eta A) S - \beta_1 V S + \rho R$,
$\dot E = \beta(I + \eta A) S + \beta_1 V S - T_1 E$,
$\dot A = X_1 E - C_1 A$,
$\dot I = k_1\gamma E + v_1\phi A - Y_1 I$,
$\dot R = v_2(1-\phi) A + \epsilon I - (\rho + \omega) R$ and
$\dot V = m_1 A + m_2 I - \tau_1 V$. -/
noncomputable def field (P : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![P.Λ - P.ω * x 0 - P.β * (x 3 + P.η * x 2) * x 0 - P.β₁ * x 5 * x 0
      + P.ρ * x 4,
    P.β * (x 3 + P.η * x 2) * x 0 + P.β₁ * x 5 * x 0 - P.T₁ * x 1,
    P.X₁ * x 1 - P.C₁ * x 2,
    P.k₁ * P.γ * x 1 + P.v₁ * P.φ * x 2 - P.Y₁ * x 3,
    P.v₂ * (1 - P.φ) * x 2 + P.ε * x 3 - (P.ρ + P.ω) * x 4,
    P.m₁ * x 2 + P.m₂ * x 3 - P.τ₁ * x 5]

/-- The disease-free state, with susceptible population `Λ / ω`. -/
noncomputable def diseaseFree (P : Params) : Fin 6 → ℝ := ![P.Λ / P.ω, 0, 0, 0, 0, 0]

/-- The biologically feasible region: nonnegative coordinates and total host population
at most `Λ / ω`; the environmental coordinate is nonnegative. -/
def Feasible (P : Params) (x : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.Λ / P.ω

/-- New infections at the disease-free state, in infected-coordinate order `(E, A, I, V)`.
Only the exposed class receives new infections. -/
noncomputable def newInfectionMatrix (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, (P.Λ / P.ω) * P.η * P.β, (P.Λ / P.ω) * P.β, (P.Λ / P.ω) * P.β₁;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The transfer matrix in infected-coordinate order `(E, A, I, V)`, with infected dynamics
given by new infections minus transfers. -/
noncomputable def transitionMatrix (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![P.T₁, 0, 0, 0;
     -P.X₁, P.C₁, 0, 0;
     -(P.k₁ * P.γ), -(P.v₁ * P.φ), P.Y₁, 0;
     0, -P.m₁, -P.m₂, P.τ₁]

/-- Direct infections seeded during the asymptomatic stage. -/
noncomputable def R_A (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β * (P.η * P.X₁ / P.C₁))

/-- Direct infections seeded during the symptomatic stage, including progression through `A`.
-/
noncomputable def R_I (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β * (P.k₁ * P.γ / P.Y₁ + P.Q₁ / (P.Y₁ * P.C₁)))

/-- Environmental infections seeded by asymptomatic shedding. -/
noncomputable def R_Ae (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β₁ * (P.m₁ * P.X₁ / (P.τ₁ * P.C₁)))

/-- Environmental infections seeded by symptomatic shedding, including progression through `A`.
-/
noncomputable def R_Ie (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) *
    (P.β₁ * (P.m₂ * P.k₁ * P.γ / (P.τ₁ * P.Y₁) + P.m₂ * P.Q₁ / (P.τ₁ * P.Y₁ * P.C₁)))

end Params

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped ENNReal NNReal

private theorem radius_first_row (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hz : ∀ i, i ≠ 0 → ∀ j, M i j = 0) (h : 0 ≤ M 0 0) :
    (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal = M 0 0 := by
  let K := M.map (algebraMap ℝ ℂ)
  have hk (i : Fin 4) (hi : i ≠ 0) (j : Fin 4) : K i j = 0 := by
    simp [K, hz i hi j]
  have ht : K.IsUpperTriangular := by
    intro i j hji
    exact hk i (ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hji)) j
  have hs (z : ℂ) : z ∈ spectrum ℂ K ↔ z = K 0 0 ∨ z = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, K.charpoly_of_isUpperTriangular ht,
      Fin.prod_univ_four, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]
    simp [Polynomial.IsRoot, sub_eq_zero]
  have hr : spectralRadius ℂ K = (‖K 0 0‖₊ : ℝ≥0∞) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup₂_le fun z hz' => ?_
      rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, hs, Set.mem_singleton_iff] at hz'
      rcases hz' with (rfl | rfl) | rfl <;> simp
    · exact le_iSup₂ (f := fun z (_ : z ∈ quasispectrum ℂ K) => (‖z‖₊ : ℝ≥0∞)) _
        (spectrum_subset_quasispectrum ℂ K ((hs _).mpr (Or.inl rfl)))
  rw [hr, ENNReal.coe_toReal]
  simp [K, abs_of_nonneg h]

variable (P : Params)

private theorem rates (hP : Admissible P) :
    0 < P.T₁ ∧ 0 < P.C₁ ∧ 0 < P.Y₁ ∧ 0 < P.X₁ := by
  obtain ⟨_, hw, ha, _, _, _, hk, hk', hg, hg', hv, hv', hf, hf', he, _⟩ := hP
  have hgc := sub_pos.mpr hg'
  have hfc := sub_pos.mpr hf'
  unfold Params.T₁ Params.C₁ Params.Y₁ Params.X₁
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private theorem transfer_unit (hP : Admissible P) : IsUnit P.transitionMatrix.det := by
  have ht : P.transitionMatrix.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert hij; decide)
  rw [Matrix.det_of_isLowerTriangular _ ht, Fin.prod_univ_four]
  change IsUnit (P.T₁ * P.C₁ * P.Y₁ * P.τ₁)
  obtain ⟨ht', hc, hy, _⟩ := rates P hP
  have htau : 0 < P.τ₁ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hP
    exact h
  exact isUnit_iff_ne_zero.mpr (by positivity)

private noncomputable def times : Fin 4 → ℝ :=
  let a := P.X₁ / P.T₁ / P.C₁
  let i := (P.k₁ * P.γ / P.T₁ + P.v₁ * P.φ * a) / P.Y₁
  ![1 / P.T₁, a, i, (P.m₁ * a + P.m₂ * i) / P.τ₁]

private theorem transfer_times (hP : Admissible P) :
    P.transitionMatrix *ᵥ times P = Pi.single 0 1 := by
  obtain ⟨ht, hc, hy, _⟩ := rates P hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htau⟩ := hP
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Params.transitionMatrix, times,
      mul_inv_cancel₀ ht.ne', mul_div_cancel₀ _ hc.ne',
      mul_div_cancel₀ _ hy.ne', mul_div_cancel₀ _ htau.ne'] <;> ring

private theorem exposed_column (hP : Admissible P) :
    P.transitionMatrix⁻¹.col 0 = times P := by
  rw [← Matrix.mulVec_single_one, ← transfer_times P hP, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (transfer_unit P hP), Matrix.one_mulVec]

private theorem entry (hP : Admissible P) :
    (P.newInfectionMatrix * P.transitionMatrix⁻¹) 0 0 =
      P.R_A + P.R_I + P.R_Ae + P.R_Ie := by
  change ((P.newInfectionMatrix * P.transitionMatrix⁻¹).col 0) 0 = _
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    exposed_column P hP]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Params.newInfectionMatrix, times,
    Params.R_A, Params.R_I, Params.R_Ae, Params.R_Ie, Params.Q₁, div_eq_mul_inv]
  ring

private theorem routes_pos (hP : Admissible P) : 0 < P.R_A + P.R_I + P.R_Ae + P.R_Ie := by
  obtain ⟨ht, hc, hy, hx⟩ := rates P hP
  obtain ⟨hl, hw, _, hb, he, hb', hk, _, hg, _, hv, _, hf, _, _, _, hm, hm', htau⟩ := hP
  unfold Params.R_A Params.R_I Params.R_Ae Params.R_Ie Params.Q₁
  positivity

/-- **Four transmission routes.** In the direct and environmental model with positive rates
and branching fractions strictly between zero and one, the next-generation spectral radius
is the sum of direct and surface-mediated contributions from both asymptomatic and symptomatic
hosts. The formula is derived here from the exposed column of the inverse transfer matrix.

Source: [J. K. K. Asamoah et al., *Global stability and cost-effectiveness analysis of COVID-19
considering the impact of the environment: using data from Ghana* (§2, model (1),
Eqs. (9)–(11))][asamoah2020environment]. -/
theorem R0_eq_routes (hP : Admissible P) :
    R0 P.newInfectionMatrix P.transitionMatrix = P.R_A + P.R_I + P.R_Ae + P.R_Ie := by
  have hz (i : Fin 4) (hi : i ≠ 0) (j : Fin 4) :
      (P.newInfectionMatrix * P.transitionMatrix⁻¹) i j = 0 := by
    have hrow (k : Fin 4) : P.newInfectionMatrix i k = 0 := by
      fin_cases i <;> fin_cases k <;> first | exact (hi rfl).elim | rfl
    simp [Matrix.mul_apply, hrow]
  have h := entry P hP
  exact (radius_first_row _ hz (h.symm ▸ (routes_pos P hP).le)).trans h

/-- **Expanded reproduction number.** For admissible parameters the direct and environmental
model has the following reproduction number, with progression through both infected host
stages accounted for by `Q₁`. Derived here by regrouping the four routes.

Source: [J. K. K. Asamoah et al., *Global stability and cost-effectiveness analysis of COVID-19
considering the impact of the environment: using data from Ghana* (§2, model (1),
Eqs. (9)–(11))][asamoah2020environment]. -/
theorem R0_expanded (hP : Admissible P) :
    R0 P.newInfectionMatrix P.transitionMatrix =
      P.Λ / (P.ω * P.T₁) *
        (P.β * (P.η * P.X₁ / P.C₁ + P.k₁ * P.γ / P.Y₁ + P.Q₁ / (P.Y₁ * P.C₁)) +
          P.β₁ * (P.m₁ * P.X₁ / (P.τ₁ * P.C₁) + P.m₂ * P.k₁ * P.γ / (P.τ₁ * P.Y₁) +
            P.m₂ * P.Q₁ / (P.τ₁ * P.Y₁ * P.C₁))) := by
  rw [R0_eq_routes P hP]
  unfold Params.R_A Params.R_I Params.R_Ae Params.R_Ie
  ring

/-- **Disease-free equilibrium.** If natural mortality is nonzero, setting the susceptible
population to recruitment divided by natural mortality, with all other compartments empty,
makes all six derivatives vanish. Derived here by substitution in the model field.

Source: [J. K. K. Asamoah et al., *Global stability and cost-effectiveness analysis of COVID-19
considering the impact of the environment: using data from Ghana*
(§2, model (1))][asamoah2020environment]. -/
theorem field_diseaseFree (hw : P.ω ≠ 0) : P.field P.diseaseFree = 0 := by
  funext i
  fin_cases i <;> simp [Params.field, Params.diseaseFree, mul_div_cancel₀ _ hw]

end WantedExt.Biology.DirectEnvironmentalReproductionWanted
