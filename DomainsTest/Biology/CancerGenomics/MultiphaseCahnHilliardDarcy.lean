/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
public import Domains.Biology.CancerGenomics.TwoPhaseSharpInterface

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the multiphase Cahn–Hilliard–Darcy tumour model

The tangent projection of a concrete vector, the column sums and the positivity of the
bare-mobility tensor of three unit bare mobilities, and a non-vacuity witness for the model and
its smooth solutions: two phases in one space dimension with the product potential
$4\varphi_1^2\varphi_2^2$, the gradient energy $|\nabla\varphi_1|^2 + |\nabla\varphi_2|^2$,
$K = A = B = 1$, the bare-mobility tensor of unit bare mobilities, a unit nutrient mobility, no
chemical energy and no sources. Its smooth solution is the stationary interface
$\varphi(t, x) = (\frac{1 - \phi(x)}2, \frac{1 + \phi(x)}2)$ with $\phi(x) = \tanh(x / \sqrt 2)$,
chemical potentials $\mu_1 = \mu_2 = 1 - \phi(x)^2$, zero velocity, pressure and nutrient. The
volume fractions are not constant; the velocity, the pressure, the nutrient and the sources of
this joint witness are zero.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy MetaMathlibExt
open scoped ContDiff

/-! ### The tangent projection and the bare-mobility tensor -/

example : tangentProj ![(1 : ℝ), 2, 3] = ![-1, 0, 1] := by
  funext i
  fin_cases i <;> norm_num [tangentProj, Fin.sum_univ_three]

example (f : Fin 3 → ℝ) : ∑ i, tangentProj f i = 0 := sum_tangentProj (by norm_num) f

example (j : Fin 3) : ∑ i, bareMobilityTensor (fun _ _ => (1 : ℝ)) 0 i j = 0 :=
  sum_bareMobilityTensor _ _ (by norm_num) j

example (ζ : Fin 3 → ℝ) : 0 ≤ ∑ i, ∑ j, bareMobilityTensor (fun _ _ => (1 : ℝ)) 0 i j * ζ j * ζ i :=
  quadForm_bareMobilityTensor_nonneg _ _ (fun _ => zero_le_one) (by norm_num) ζ

/-- The bare-mobility tensor of three unit bare mobilities is `δᵢⱼ - 1/3`. -/
example (i j : Fin 3) :
    bareMobilityTensor (fun _ _ => (1 : ℝ)) 0 i j = (if i = j then 1 else 0) - 1 / 3 := by
  simp only [bareMobilityTensor, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  norm_num

/-! ### Calculus helpers -/

theorem partialDeriv_const' {n : ℕ} (c : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    partialDeriv (fun _ : Fin n → ℝ => c) k x = 0 := by
  simp [partialDeriv_spec]

theorem partialDeriv_apply_zero (g : ℝ → ℝ) (x : Fin 1 → ℝ) :
    partialDeriv (fun y : Fin 1 → ℝ => g (y 0)) 0 x = deriv g (x 0) := by
  rw [partialDeriv_spec]
  have h : (fun t : ℝ => g ((x + t • (Pi.single 0 1 : Fin 1 → ℝ)) 0)) = fun t => g (x 0 + t) := by
    funext t
    simp
  rw [h, deriv_comp_const_add, add_zero]

theorem contDiff_interfaceProfile : ContDiff ℝ ∞ interfaceProfile := by
  have h : interfaceProfile = fun z => Real.sinh (z / √2) / Real.cosh (z / √2) := by
    funext z
    simp [interfaceProfile, Real.tanh_eq_sinh_div_cosh]
  rw [h]
  exact (Real.contDiff_sinh.comp (contDiff_id.div_const _)).div
    (Real.contDiff_cosh.comp (contDiff_id.div_const _)) fun z => (Real.cosh_pos _).ne'

theorem hasDerivAt_sq_affine (a b : ℝ) :
    HasDerivAt (fun s : ℝ => (a + s * b) ^ 2) (2 * a * b) 0 := by
  have hl : HasDerivAt (fun s : ℝ => a + s * b) (1 * b) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h : HasDerivAt (fun s : ℝ => (a + s * b) ^ 2)
      (((2 : ℕ) : ℝ) * (a + 0 * b) ^ (2 - 1) * (1 * b)) 0 := hl.pow 2
  convert h using 1
  norm_num

theorem gradEnergyGrad_twoPhaseGradientEnergy (u : Fin 2 → ℝ) (G : Fin 2 → Fin 1 → ℝ)
    (i : Fin 2) : gradEnergyGrad twoPhaseGradientEnergy u G i 0 = 2 * G i 0 := by
  have h : (fun s : ℝ => twoPhaseGradientEnergy u
      (G + s • (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ))) =
      fun s =>
        (G 0 0 + s * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 0 0) ^ 2 +
          (G 1 0 + s * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 1 0) ^ 2 :=
      by
    funext s
    simp [twoPhaseGradientEnergy]
  have hD : HasDerivAt (fun s : ℝ =>
      (G 0 0 + s * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 0 0) ^ 2 +
        (G 1 0 + s * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 1 0) ^ 2)
      (2 * G 0 0 * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 0 0 +
        2 * G 1 0 * (Pi.single i (Pi.single (0 : Fin 1) (1 : ℝ)) : Fin 2 → Fin 1 → ℝ) 1 0) 0 :=
    (hasDerivAt_sq_affine _ _).add (hasDerivAt_sq_affine _ _)
  simp only [gradEnergyGrad]
  rw [h, hD.deriv]
  fin_cases i <;> simp

theorem partialDeriv_productPotential (u : Fin 2 → ℝ) :
    partialDeriv productPotential 0 u = 8 * u 0 * u 1 ^ 2 ∧
      partialDeriv productPotential 1 u = 8 * u 0 ^ 2 * u 1 := by
  have hl0 : HasDerivAt (fun t : ℝ => u 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (u 0)
  have hl1 : HasDerivAt (fun t : ℝ => u 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (u 1)
  have h1' : HasDerivAt (fun t : ℝ => 4 * (u 0 + t) ^ 2 * u 1 ^ 2)
      (4 * (((2 : ℕ) : ℝ) * (u 0 + 0) ^ (2 - 1) * 1) * u 1 ^ 2) 0 :=
    ((hl0.pow 2).const_mul 4).mul_const (u 1 ^ 2)
  have h2' : HasDerivAt (fun t : ℝ => 4 * u 0 ^ 2 * (u 1 + t) ^ 2)
      (4 * u 0 ^ 2 * (((2 : ℕ) : ℝ) * (u 1 + 0) ^ (2 - 1) * 1)) 0 :=
    (hl1.pow 2).const_mul (4 * u 0 ^ 2)
  have h1 : HasDerivAt (fun t : ℝ => 4 * (u 0 + t) ^ 2 * u 1 ^ 2) (8 * u 0 * u 1 ^ 2) 0 := by
    convert h1' using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, add_zero, Nat.cast_ofNat]
    ring
  have h2 : HasDerivAt (fun t : ℝ => 4 * u 0 ^ 2 * (u 1 + t) ^ 2) (8 * u 0 ^ 2 * u 1) 0 := by
    convert h2' using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, add_zero, Nat.cast_ofNat]
    ring
  constructor
  · rw [partialDeriv_spec]
    have e : (fun t : ℝ => productPotential (u + t • Pi.single 0 1)) =
        fun t => 4 * (u 0 + t) ^ 2 * u 1 ^ 2 := by
      funext t
      simp [productPotential]
    rw [e, h1.deriv]
  · rw [partialDeriv_spec]
    have e : (fun t : ℝ => productPotential (u + t • Pi.single 1 1)) =
        fun t => 4 * u 0 ^ 2 * (u 1 + t) ^ 2 := by
      funext t
      simp [productPotential]
    rw [e, h2.deriv]

/-! ### A stationary interface solving the model -/

/-- Two phases in one space dimension: product potential, two-phase gradient energy,
`K = A = B = 1`, the bare-mobility tensor of unit bare mobilities, unit nutrient mobility, no
chemical energy and no sources. -/
noncomputable def heteroclinicModel : Model 2 1 1 where
  K := 1
  A := 1
  B := 1
  Ψ := productPotential
  a := twoPhaseGradientEnergy
  N := fun _ _ => 0
  C := fun u _ => bareMobilityTensor (fun _ _ => 1) u
  D := fun _ _ => 1
  U := fun _ _ => 0
  S := fun _ _ => 0
  K_pos := one_pos
  A_pos := one_pos
  B_pos := one_pos
  contDiff_Ψ := by
    unfold productPotential
    fun_prop
  contDiff_a := by
    simp only [twoPhaseGradientEnergy, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    fun_prop
  contDiff_N := contDiff_const
  contDiff_C := fun i j => by
    simp only [bareMobilityTensor]
    exact contDiff_const
  contDiff_D := fun _ _ => contDiff_const

/-- The stationary interface `φ = ((1 - tanh(x/√2))/2, (1 + tanh(x/√2))/2)` with
`μ₁ = μ₂ = 1 - tanh(x/√2)^2` and zero velocity, pressure and nutrient. -/
noncomputable def heteroclinicState : State 2 1 1 where
  v := fun _ _ _ => 0
  p := fun _ _ => 0
  φ := fun _ x => twoPhaseState (interfaceProfile (x 0))
  μ := fun _ x _ => 1 - interfaceProfile (x 0) ^ 2
  σ := fun _ _ _ => 0

theorem spatialGrad_heteroclinic (t : ℝ) (y : Fin 1 → ℝ) :
    spatialGrad (heteroclinicState.φ t) y 0 0 = -(deriv interfaceProfile (y 0)) / 2 ∧
      spatialGrad (heteroclinicState.φ t) y 1 0 = deriv interfaceProfile (y 0) / 2 := by
  have hd := (hasDerivAt_interfaceProfile (y 0)).differentiableAt.hasDerivAt
  constructor
  · simp only [spatialGrad, heteroclinicState]
    rw [show (fun y' : Fin 1 → ℝ => twoPhaseState (interfaceProfile (y' 0)) 0) =
        fun y' => (1 - interfaceProfile (y' 0)) / 2 from by funext y'; simp [twoPhaseState]]
    rw [partialDeriv_apply_zero (fun z => (1 - interfaceProfile z) / 2) y,
      ((hd.const_sub 1).div_const 2).deriv]
  · simp only [spatialGrad, heteroclinicState]
    rw [show (fun y' : Fin 1 → ℝ => twoPhaseState (interfaceProfile (y' 0)) 1) =
        fun y' => (1 + interfaceProfile (y' 0)) / 2 from by funext y'; simp [twoPhaseState]]
    rw [partialDeriv_apply_zero (fun z => (1 + interfaceProfile z) / 2) y,
      ((hd.const_add 1).div_const 2).deriv]

theorem projChemPot_heteroclinic (t : ℝ) :
    projChemPot heteroclinicState t = fun _ _ => 0 := by
  funext y i
  simp only [projChemPot, tangentProj, heteroclinicState, Fin.sum_univ_two]
  ring

theorem phaseFlux_heteroclinic (t : ℝ) (y : Fin 1 → ℝ) (i : Fin 2) (k : Fin 1) :
    phaseFlux heteroclinicModel heteroclinicState t y i k = 0 := by
  simp [phaseFlux, projChemPot_heteroclinic, spatialGrad, partialDeriv_const']

theorem speciesPot_heteroclinic (t : ℝ) (y : Fin 1 → ℝ) :
    speciesPot heteroclinicModel heteroclinicState t y = fun _ => 0 := by
  funext m
  simp [speciesPot, chemSpecies, heteroclinicModel, partialDeriv_const']

/-- The energy flux of the stationary interface vanishes. -/
theorem energyFlux_heteroclinic (t : ℝ) :
    energyFlux heteroclinicModel heteroclinicState t = fun _ _ => 0 := by
  funext y k
  simp only [energyFlux, phaseFlux_heteroclinic, speciesPot_heteroclinic, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  simp [timeDeriv, heteroclinicState, heteroclinicModel]

/-- The boundary terms of the witness vanish on every bounded domain, as the free-energy
monotonicity statement assumes. -/
example (t : ℝ) (Ω : Set (Fin 1 → ℝ)) :
    ∫ x in Ω, spatialDiv (energyFlux heteroclinicModel heteroclinicState t) x = 0 := by
  simp [energyFlux_heteroclinic, spatialDiv, partialDeriv_const']

/-- **Non-vacuity of smooth solutions.** The stationary interface is a smooth solution of the
two-phase model on every time set and every spatial set. -/
theorem heteroclinic_isSmoothSolution (I : Set ℝ) (Ω : Set (Fin 1 → ℝ)) :
    IsSmoothSolution heteroclinicModel heteroclinicState I Ω := by
  have hs := contDiff_interfaceProfile
  have hflux := phaseFlux_heteroclinic
  have hspec := speciesPot_heteroclinic
  refine
    { contDiff_v := fun _ => contDiff_const
      contDiff_p := contDiff_const
      contDiff_φ := fun i => ?_
      contDiff_μ := fun _ => ?_
      contDiff_σ := fun _ => contDiff_const
      sum_φ := ?_
      div_v := ?_
      darcy := ?_
      phase_eq := ?_
      chemPot_eq := ?_
      species_eq := ?_ }
  · fin_cases i <;> simp only [heteroclinicState, twoPhaseState, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  · simp only [heteroclinicState]
    fun_prop
  · intro t _ x _
    simp only [heteroclinicState, twoPhaseState, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · intro t _ x _
    simp [spatialDiv, heteroclinicState, heteroclinicModel, partialDeriv_const']
  · intro t _ x _ k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain ⟨h0, h1⟩ := spatialGrad_heteroclinic t x
    simp only [heteroclinicModel, chemPhase, partialDeriv_const', Fin.sum_univ_two, h0, h1]
    simp only [heteroclinicState, partialDeriv_const']
    ring
  · intro t _ x _ i
    simp only [spatialDiv, hflux, partialDeriv_const']
    simp [timeDeriv, heteroclinicState, heteroclinicModel, partialDeriv_const']
  · intro t _ x _ i
    have hd2 := hasDerivAt_deriv_interfaceProfile (x 0)
    obtain ⟨hp0, hp1⟩ := partialDeriv_productPotential (twoPhaseState (interfaceProfile (x 0)))
    have hgradφ : ∀ y, spatialGrad (heteroclinicState.φ t) y =
        ![fun _ => -(deriv interfaceProfile (y 0)) / 2,
          fun _ => deriv interfaceProfile (y 0) / 2] := by
      intro y
      obtain ⟨g0, g1⟩ := spatialGrad_heteroclinic t y
      funext j k
      obtain rfl : k = 0 := Subsingleton.elim _ _
      fin_cases j
      · simpa using g0
      · simpa using g1
    have hEP : ∀ y (G : Fin 2 → Fin 1 → ℝ) j,
        gradEnergyPhase twoPhaseGradientEnergy y G j = 0 := by
      intro y G j
      simp [gradEnergyPhase, twoPhaseGradientEnergy, partialDeriv_const']
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      have hdiv : spatialDiv (fun y k => gradEnergyGrad heteroclinicModel.a
          (heteroclinicState.φ t y) (spatialGrad (heteroclinicState.φ t) y) 0 k) x =
          -(interfaceProfile (x 0) ^ 3 - interfaceProfile (x 0)) := by
        have e : (fun y : Fin 1 → ℝ => gradEnergyGrad heteroclinicModel.a
            (heteroclinicState.φ t y) (spatialGrad (heteroclinicState.φ t) y) 0 0) =
            fun y => -deriv interfaceProfile (y 0) := by
          funext y
          simp only [heteroclinicModel, gradEnergyGrad_twoPhaseGradientEnergy, hgradφ,
            Matrix.cons_val_zero]
          ring
        simp only [spatialDiv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hn : HasDerivAt (fun z => -deriv interfaceProfile z)
            (-(interfaceProfile (x 0) ^ 3 - interfaceProfile (x 0))) (x 0) := hd2.neg
        rw [e, partialDeriv_apply_zero (fun z => -deriv interfaceProfile z) x, hn.deriv]
      rw [hdiv]
      simp only [heteroclinicModel, heteroclinicState, hEP, chemPhase, partialDeriv_const']
      rw [hp0]
      simp only [twoPhaseState, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      have hdiv : spatialDiv (fun y k => gradEnergyGrad heteroclinicModel.a
          (heteroclinicState.φ t y) (spatialGrad (heteroclinicState.φ t) y) 1 k) x =
          interfaceProfile (x 0) ^ 3 - interfaceProfile (x 0) := by
        have e : (fun y : Fin 1 → ℝ => gradEnergyGrad heteroclinicModel.a
            (heteroclinicState.φ t y) (spatialGrad (heteroclinicState.φ t) y) 1 0) =
            fun y => deriv interfaceProfile (y 0) := by
          funext y
          simp only [heteroclinicModel, gradEnergyGrad_twoPhaseGradientEnergy, hgradφ,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        simp only [spatialDiv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rw [e, partialDeriv_apply_zero (fun z => deriv interfaceProfile z) x, hd2.deriv]
      rw [hdiv]
      simp only [heteroclinicModel, heteroclinicState, hEP, chemPhase, partialDeriv_const']
      rw [hp1]
      simp only [twoPhaseState, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · intro t _ x _ m
    simp only [spatialDiv, speciesFlux, spatialGrad, hspec, partialDeriv_const', mul_zero,
      Finset.sum_const_zero]
    simp [timeDeriv, heteroclinicState, heteroclinicModel, partialDeriv_const']

/-- The witness on a bounded open domain, as in the energy identity. -/
example : IsSmoothSolution heteroclinicModel heteroclinicState Set.univ (Metric.ball 0 1) :=
  heteroclinic_isSmoothSolution _ _

/-- The mobility tensors of the witness model are positive semidefinite, so its dissipation
density is nonnegative. -/
example (t : ℝ) (x : Fin 1 → ℝ) : 0 ≤ dissipation heteroclinicModel heteroclinicState t x := by
  refine dissipation_nonneg _ _ (fun u _ ξ => ?_) (fun u _ η => ?_) t x
  · exact quadForm_bareMobilityTensor_nonneg (fun _ _ => (1 : ℝ)) u (fun _ => zero_le_one)
      (by norm_num) ξ
  · simp only [heteroclinicModel, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, one_mul]
    exact mul_self_nonneg _

/-! ### The free energy and the terms of its balance -/

/-- The witness has no source power and no volume-change power. -/
example (t : ℝ) (x : Fin 1 → ℝ) :
    sourcePower heteroclinicModel heteroclinicState t x = 0 ∧
      volumeChangePower heteroclinicModel heteroclinicState t x = 0 := by
  constructor <;> simp [sourcePower, volumeChangePower, heteroclinicModel]

/-- At the centre of the interface the free-energy density of the witness is
`Ψ + a = 1/4 + 1/4`. -/
example (t : ℝ) : energyDensity heteroclinicModel heteroclinicState t 0 = 1 / 2 := by
  obtain ⟨g0, g1⟩ := spatialGrad_heteroclinic t 0
  have hr : deriv interfaceProfile 0 ^ 2 = 1 / 2 := by
    have h := deriv_interfaceProfile_sq 0
    rw [interfaceProfile_zero, twoPhasePotential] at h
    norm_num at h
    linarith
  simp only [energyDensity, heteroclinicModel, twoPhaseGradientEnergy, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, g0, g1, Pi.zero_apply]
  simp only [heteroclinicState, productPotential, twoPhaseState, Pi.zero_apply,
    interfaceProfile_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / 2 : ℝ) * hr

/-- The uniform mixture `φ = (1/2, 1/2)`, with zero velocity, pressure and nutrient and
`μ = (1, 1)`. -/
noncomputable def uniformState : State 2 1 1 where
  v := fun _ _ _ => 0
  p := fun _ _ => 0
  φ := fun _ _ => ![1 / 2, 1 / 2]
  μ := fun _ _ _ => 1
  σ := fun _ _ _ => 0

/-- The free energy of the uniform mixture on the unit interval is `Ψ(1/2, 1/2) = 1/4`. -/
example (t : ℝ) : freeEnergy heteroclinicModel uniformState (Set.Icc 0 1) t = 1 / 4 := by
  have he : ∀ x, energyDensity heteroclinicModel uniformState t x = 1 / 4 := by
    intro x
    simp only [energyDensity, heteroclinicModel, uniformState, productPotential,
      twoPhaseGradientEnergy, spatialGrad, partialDeriv_const', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  simp only [freeEnergy, he, MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [MeasureTheory.Measure.real, Real.volume_Icc_pi_toReal zero_le_one]
  norm_num

/-- The model `heteroclinicModel` with chemical energy `σ²/2` and unit nutrient supply
`S = 1`. -/
noncomputable def supplyModel : Model 2 1 1 :=
  { heteroclinicModel with
    N := twoPhaseChemicalEnergy 1 0
    S := fun _ _ _ => 1
    contDiff_N := by
      unfold twoPhaseChemicalEnergy
      fun_prop }

/-- The uniform mixture with nutrient density `σ = 2`. -/
noncomputable def nutrientState : State 2 1 1 := { uniformState with σ := fun _ _ _ => 2 }

/-- With unit supply and `N_σ = σ = 2`, the source power is `+ S · N_σ = 2`. -/
example (t : ℝ) (x : Fin 1 → ℝ) : sourcePower supplyModel nutrientState t x = 2 := by
  have h := chemSpecies_twoPhaseChemicalEnergy 1 0 (nutrientState.φ t x) (nutrientState.σ t x)
  simp only [sourcePower, speciesPot, supplyModel, heteroclinicModel, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, h, one_mul]
  simp [nutrientState]

end DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
