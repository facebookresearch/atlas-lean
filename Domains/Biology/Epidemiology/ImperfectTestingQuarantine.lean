/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# SIR model with imperfect testing and quarantine

`WantedExt.Biology.ImperfectTestingQuarantineWanted.Parameters` specifies the rates and tests.
`WantedExt.Biology.ImperfectTestingQuarantineWanted.mixingPopulation` and
`WantedExt.Biology.ImperfectTestingQuarantineWanted.totalPopulation` give population counts.
`WantedExt.Biology.ImperfectTestingQuarantineWanted.vectorField`,
`WantedExt.Biology.ImperfectTestingQuarantineWanted.newInfections`, and
`WantedExt.Biology.ImperfectTestingQuarantineWanted.infectionTransfers` define the dynamics.
`WantedExt.Biology.ImperfectTestingQuarantineWanted.infectedSlice`,
`WantedExt.Biology.ImperfectTestingQuarantineWanted.infectionMatrix`, and
`WantedExt.Biology.ImperfectTestingQuarantineWanted.transferMatrix` define the infected Jacobians.

## Main results

* `WantedExt.Biology.ImperfectTestingQuarantineWanted.diagnostic_test_model` establishes
  conservation, disease-free equilibria, and the reproduction number and its monotonicity.

## References

O. Akman, S. Chauhan, A. Ghosh et al., "The hard lessons and shifting modeling trends
of COVID-19 dynamics: multiresolution modeling approach", Bulletin of Mathematical Biology
(2021), "Diagnostic Test Model", system (1) and next-generation computation.
https://doi.org/10.1007/s11538-021-00959-4
-/

@[expose] public section

namespace WantedExt.Biology.ImperfectTestingQuarantineWanted

open Matrix

/-- Population, epidemiological rates, and the sensitivity and specificity of the active
infection test (`A`) and antibody test (`B`). -/
structure Parameters where
  N : ℝ
  β : ℝ
  γ : ℝ
  α : ℝ
  ρ : ℝ
  φ : ℝ
  σA : ℝ
  τA : ℝ
  σB : ℝ
  τB : ℝ

/-- The mixing population $N - Q_S - Q_I - Q_R$: the population $N$ minus the three quarantined
compartments. Coordinates are $(S, Q_S, I, Q_I, R, Q_R)$. -/
def mixingPopulation (p : Parameters) (x : Fin 6 → ℝ) : ℝ :=
  p.N - x 1 - x 3 - x 5

/-- **Total population in the imperfect-testing and quarantine model.** The total population in
the six compartments. -/
def totalPopulation (x : Fin 6 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5

/-- The diagnostic-test SIR vector field, in coordinate order $(S, Q_S, I, Q_I, R, Q_R)$. With
$M = N - Q_S - Q_I - Q_R$, its components are
$S' = -\beta S I / M + \alpha R + \phi (1 - \tau_B) Q_S - \rho (1 - \tau_A) S$,
$Q_S' = \rho (1 - \tau_A) S - \phi (1 - \tau_B) Q_S$,
$I' = \beta S I / M - \rho \sigma_A I - \gamma I$,
$Q_I' = \rho \sigma_A I - \gamma Q_I$,
$R' = \gamma (I + Q_I) - \rho (1 - \tau_A) R + \phi \sigma_B Q_R - \alpha R$ and
$Q_R' = \rho (1 - \tau_A) R - \phi \sigma_B Q_R$.
Transmission is defined on the domain $M > 0$. -/
noncomputable def vectorField (p : Parameters) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-p.β * x 0 * x 2 / mixingPopulation p x + p.α * x 4 +
      p.φ * (1 - p.τB) * x 1 - p.ρ * (1 - p.τA) * x 0,
    p.ρ * (1 - p.τA) * x 0 - p.φ * (1 - p.τB) * x 1,
    p.β * x 0 * x 2 / mixingPopulation p x - p.ρ * p.σA * x 2 - p.γ * x 2,
    p.ρ * p.σA * x 2 - p.γ * x 3,
    p.γ * (x 2 + x 3) - p.ρ * (1 - p.τA) * x 4 +
      p.φ * p.σB * x 5 - p.α * x 4,
    p.ρ * (1 - p.τA) * x 4 - p.φ * p.σB * x 5]

/-- **New infections in the imperfect-testing and quarantine model.** Appearance of new
infections in infected coordinates $(I, Q_I)$: the map
$(\beta S I / (N - Q_S - Q_I - Q_R), 0)$, so new infections enter only $I$. -/
noncomputable def newInfections (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![p.β * x 0 * x 2 / mixingPopulation p x, 0]

/-- The net transfers other than new infections in the infected coordinates $(I, Q_I)$:
$(\rho \sigma_A I + \gamma I, \gamma Q_I - \rho \sigma_A I)$. -/
def infectionTransfers (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![p.ρ * p.σA * x 2 + p.γ * x 2, p.γ * x 3 - p.ρ * p.σA * x 2]

/-- Vary the infected coordinates while holding the four uninfected coordinates fixed. -/
def infectedSlice (x : Fin 6 → ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, z 0, z 1, x 4, x 5]

/-- The infection Jacobian with respect to $(I, Q_I)$. -/
noncomputable def infectionMatrix (p : Parameters) (x : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun z => newInfections p (infectedSlice x z)) ![x 2, x 3]).toLinearMap

/-- The transfer Jacobian with respect to $(I, Q_I)$. -/
noncomputable def transferMatrix (p : Parameters) (x : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun z => infectionTransfers p (infectedSlice x z)) ![x 2, x 3]).toLinearMap

private theorem vector_identities (p : Parameters) (x : Fin 6 → ℝ) :
    totalPopulation (vectorField p x) = 0 ∧
    ![vectorField p x 2, vectorField p x 3] = newInfections p x - infectionTransfers p x := by
  constructor
  · simp [totalPopulation, vectorField]
    ring
  · ext i
    fin_cases i <;> simp [vectorField, newInfections, infectionTransfers]; ring

private theorem disease_free_equilibrium (p : Parameters) (S QS : ℝ) :
    vectorField p ![S, QS, 0, 0, 0, 0] = 0 ↔
      p.ρ * (1 - p.τA) * S = p.φ * (1 - p.τB) * QS := by
  constructor
  · intro h
    have := congr_fun h 1
    simpa [vectorField, sub_eq_zero] using this
  · intro h
    ext i
    fin_cases i <;> simp [vectorField, h]

private theorem disease_free_derivatives (p : Parameters) (S QS : ℝ) (hS : 0 < S)
    (hpop : S + QS = p.N) :
    HasFDerivAt (fun z => newInfections p (infectedSlice ![S, QS, 0, 0, 0, 0] z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' !![p.β, 0; 0, 0])) 0 ∧
    HasFDerivAt (fun z => infectionTransfers p (infectedSlice ![S, QS, 0, 0, 0, 0] z))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' !![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ])) 0 := by
  let e0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Fin 2 → ℝ)
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Fin 2 → ℝ)
  have hden := ((hasFDerivAt_const (p.N - QS) (0 : Fin 2 → ℝ)).sub h1)
  have hn : p.N - QS ≠ 0 := by linarith
  have hi := (hasFDerivAt_inv (by simpa using hn)).comp (0 : Fin 2 → ℝ) hden
  have hi0 := (h0.const_mul (p.β * S)).mul hi
  have hinf : HasFDerivAt (fun z : Fin 2 → ℝ =>
      p.β * S * z 0 * (p.N - QS - z 1)⁻¹)
      ((p.N - QS)⁻¹ • (p.β * S) • e0) 0 := by
    simpa [e0, Pi.mul_def, Pi.sub_def, Function.comp_def] using hi0
  constructor
  · have hd : HasFDerivAt (fun z : Fin 2 → ℝ =>
        ![p.β * S * z 0 * (p.N - QS - z 1)⁻¹, 0])
        (ContinuousLinearMap.pi
          ![(p.N - QS)⁻¹ • (p.β * S) • e0, 0]) 0 := by
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa using hinf
      · simpa using hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
    convert hd using 1
    · ext z i
      fin_cases i <;> simp [newInfections, infectedSlice, mixingPopulation, div_eq_mul_inv]
    · ext z i
      fin_cases i <;>
        simp [e0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← hpop]
      simp only [add_sub_cancel_right]
      field_simp [hS.ne']
  · have hd : HasFDerivAt (fun z : Fin 2 → ℝ =>
        ![p.ρ * p.σA * z 0 + p.γ * z 0, p.γ * z 1 - p.ρ * p.σA * z 0])
        (ContinuousLinearMap.pi
          ![(p.ρ * p.σA) • e0 + p.γ • e0,
            p.γ • e1 - (p.ρ * p.σA) • e0])
        0 := by
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [e0, Pi.add_def] using (h0.const_mul (p.ρ * p.σA)).add (h0.const_mul p.γ)
      · simpa [e0, e1, Pi.sub_def] using (h1.const_mul p.γ).sub (h0.const_mul (p.ρ * p.σA))
    convert hd using 1
    · ext z i
      fin_cases i <;> simp [infectionTransfers, infectedSlice]
    · ext z i
      fin_cases i <;>
        simp [e0, e1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem reproduction_number (F V : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hK : F * V⁻¹ = !![r, 0; 0, 0]) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F V = r := by
  have hmap : (F * V⁻¹).map (algebraMap ℝ ℂ) = diagonal ![(r : ℂ), 0] := by
    rw [hK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hrange : Set.range (![(r : ℂ), 0] : Fin 2 → ℂ) = {(r : ℂ), 0} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hmap, spectralRadius,
    quasispectrum_eq_spectrum_union_zero, spectrum_diagonal, hrange, Set.union_singleton,
    iSup_insert, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr]

private theorem transfer_inverse (p : Parameters) (hγ : 0 < p.γ)
    (hd : 0 < p.γ + p.ρ * p.σA) :
    IsUnit (!![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    !![p.β, 0; 0, 0] *
        (!![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![p.β / (p.γ + p.ρ * p.σA), 0; 0, 0] := by
  have hu : IsUnit
      (!![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp
    exact ⟨hd.ne', hγ.ne'⟩
  have hinv :
      (!![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![(p.γ + p.ρ * p.σA)⁻¹, 0;
        p.ρ * p.σA / (p.γ * (p.γ + p.ρ * p.σA)), p.γ⁻¹] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd.ne', hγ.ne']
    field_simp
    ring
  refine ⟨hu, ?_⟩
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- **Diagnostic-test SIR model and its basic reproduction number.** The six-compartment
system conserves total population along every solution on a time interval in the nonempty
mixing domain. When the total is $N$, the mixing population is $S + I + R$. A disease-free
state $(S, Q_S, 0, 0, 0, 0)$ with $S > 0$, $Q_S \ge 0$, and $S + Q_S = N$ is an equilibrium
precisely when the susceptible testing flows balance; $(N, 0, 0, 0, 0, 0)$ requires
$\rho(1 - \tau_A) = 0$. The nonnegativity of $Q_S$ expresses that compartments are population
counts. At such an equilibrium, the infection and transfer Jacobians are the displayed $F$ and
$V$, $V$ has positive diagonal and is invertible, and the spectral-radius reproduction number is
$\beta / (\gamma + \rho \sigma_A)$. This expression is nonincreasing in testing rate and
sensitivity, including the degenerate cases with zero transmission or testing. Specificity and
antibody testing enter the quarantine flows but do not enter this reproduction-number formula.

Source: O. Akman, S. Chauhan, A. Ghosh et al., "The hard lessons and shifting modeling trends
of COVID-19 dynamics: multiresolution modeling approach", Bulletin of Mathematical Biology
(2021), "Diagnostic Test Model", system (1) and next-generation computation.
https://doi.org/10.1007/s11538-021-00959-4 -/
public theorem diagnostic_test_model (p : Parameters)
    (hN : 0 < p.N) (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hα : 0 ≤ p.α)
    (hρ : 0 ≤ p.ρ) (hφ : 0 ≤ p.φ)
    (hσA : p.σA ∈ Set.Icc 0 1) (hτA : p.τA ∈ Set.Icc 0 1)
    (hσB : p.σB ∈ Set.Icc 0 1) (hτB : p.τB ∈ Set.Icc 0 1) :
    (∀ x : Fin 6 → ℝ, 0 < mixingPopulation p x →
      totalPopulation (vectorField p x) = 0 ∧
      ![vectorField p x 2, vectorField p x 3] = newInfections p x - infectionTransfers p x) ∧
    (∀ (a b : ℝ) (x : ℝ → Fin 6 → ℝ),
      (∀ t ∈ Set.uIcc a b, 0 < mixingPopulation p (x t)) →
      (∀ t ∈ Set.uIcc a b,
        HasDerivWithinAt x (vectorField p (x t)) (Set.uIcc a b) t) →
      ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
        totalPopulation (x s) = totalPopulation (x t)) ∧
    (∀ x : Fin 6 → ℝ, totalPopulation x = p.N →
      mixingPopulation p x = x 0 + x 2 + x 4) ∧
    (vectorField p ![p.N, 0, 0, 0, 0, 0] = 0 ↔ p.ρ * (1 - p.τA) = 0) ∧
    (∀ (S QS : ℝ) (hS : 0 < S) (hQS : 0 ≤ QS) (hpop : S + QS = p.N),
      (vectorField p ![S, QS, 0, 0, 0, 0] = 0 ↔
        p.ρ * (1 - p.τA) * S = p.φ * (1 - p.τB) * QS) ∧
      (p.ρ * (1 - p.τA) * S = p.φ * (1 - p.τB) * QS →
        let x₀ : Fin 6 → ℝ := ![S, QS, 0, 0, 0, 0]
        let F := infectionMatrix p x₀
        let V := transferMatrix p x₀
        0 < mixingPopulation p x₀ ∧
        HasFDerivAt (fun z => newInfections p (infectedSlice x₀ z))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' F)) 0 ∧
        HasFDerivAt (fun z => infectionTransfers p (infectedSlice x₀ z))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' V)) 0 ∧
        F = !![p.β, 0; 0, 0] ∧
        V = !![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] ∧
        0 < V 0 0 ∧ 0 < V 1 1 ∧ IsUnit V ∧
        F * V⁻¹ = !![p.β / (p.γ + p.ρ * p.σA), 0; 0, 0] ∧
        MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F V =
          p.β / (p.γ + p.ρ * p.σA))) ∧
    AntitoneOn (fun ρ : ℝ => p.β / (p.γ + ρ * p.σA)) (Set.Ici 0) ∧
    AntitoneOn (fun σA : ℝ => p.β / (p.γ + p.ρ * σA)) (Set.Icc 0 1)
    := by
  have _ := hα
  have _ := hφ
  have _ := hτA
  have _ := hσB
  have _ := hτB
  refine ⟨fun x _ => vector_identities p x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x _ hx s hs t ht
    have htotal : ∀ u ∈ Set.uIcc a b,
        HasDerivWithinAt (fun u => totalPopulation (x u)) 0 (Set.uIcc a b) u := by
      intro u hu
      have hc := hasDerivWithinAt_pi.mp (hx u hu)
      have hd := (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).add (hc 5)
      change HasDerivWithinAt (fun u => totalPopulation (x u))
        (totalPopulation (vectorField p (x u))) (Set.uIcc a b) u at hd
      simpa only [(vector_identities p (x u)).1] using hd
    have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun _ => 0) (C := 0)
      (fun u hu => by simpa using (htotal u hu).hasFDerivWithinAt)
      (fun _ _ => by simp) (convex_uIcc a b) hs ht
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hb)
      (norm_nonneg _)))).symm
  · intro x hx
    dsimp [mixingPopulation, totalPopulation] at *
    linarith
  · simpa [mul_eq_zero, hN.ne'] using disease_free_equilibrium p p.N 0
  · intro S QS hS _ hpop
    refine ⟨disease_free_equilibrium p S QS, fun _ => ?_⟩
    dsimp only
    obtain ⟨hFder, hVder⟩ := disease_free_derivatives p S QS hS hpop
    have hzero : (![0, 0] : Fin 2 → ℝ) = 0 := by
      ext i
      fin_cases i <;> rfl
    have hF : infectionMatrix p ![S, QS, 0, 0, 0, 0] = !![p.β, 0; 0, 0] := by
      unfold infectionMatrix
      simpa [hzero] using congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) =>
        LinearMap.toMatrix' f.toLinearMap) hFder.fderiv
    have hV : transferMatrix p ![S, QS, 0, 0, 0, 0] =
        !![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] := by
      unfold transferMatrix
      simpa [hzero] using congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) =>
        LinearMap.toMatrix' f.toLinearMap) hVder.fderiv
    rw [hF, hV]
    have hd : 0 < p.γ + p.ρ * p.σA :=
      add_pos_of_pos_of_nonneg hγ (mul_nonneg hρ hσA.1)
    obtain ⟨hu, hK⟩ := transfer_inverse p hγ hd
    refine ⟨?_, hFder, hVder, rfl, rfl, by simpa using hd, by simpa using hγ,
      hu, hK, reproduction_number _ _ _ (div_nonneg hβ hd.le) hK⟩
    simp [mixingPopulation]
    linarith
  · intro r hr r' _ hrr
    exact div_le_div_of_nonneg_left hβ
      (add_pos_of_pos_of_nonneg hγ (mul_nonneg hr hσA.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrr hσA.1))
  · intro s hs s' _ hss
    exact div_le_div_of_nonneg_left hβ
      (add_pos_of_pos_of_nonneg hγ (mul_nonneg hρ hs.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hss hρ))


end WantedExt.Biology.ImperfectTestingQuarantineWanted
