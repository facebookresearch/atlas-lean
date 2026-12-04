/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for genus-filtered topological RNA structures

Concrete positive and negative checks of every definition in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructures`: diagrams on `3` and `4`
nucleotides (the crossing diagram `(0, 2), (1, 3)` of genus `1`, the nested stack
`(0, 3), (1, 2)` of genus `0`), the counts `d_g(n, l)`, `s_g(m)` and `c_g(m)`, the polynomials
`𝐀`, `𝐁` and the discriminant, the substitution arguments, `κ_g(n)` and the closed forms, the
coefficient and value maps, the singularity `ρ`, the constants `μ = 1/3` and `σ² = 1/18` for
`λ = r = 1`, and the distribution function of the normalized number of arcs.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructures

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

/-- The crossing diagram with arcs `(0, 2)` and `(1, 3)`. -/
def crossing : Diagram (2 * 2) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

/-- The nested diagram with arcs `(0, 3)` and `(1, 2)`, a stack of length two. -/
def nested : Diagram (2 * 2) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

/-- The diagram on `3` nucleotides with the single arc `(0, 2)`. -/
def single : Diagram 3 :=
  ⟨Equiv.swap 0 2, by decide⟩

/-- The diagram on `3` nucleotides with no arc. -/
def empty3 : Diagram 3 :=
  ⟨1, by decide⟩

/-- The diagram on `4` nucleotides with the single arc `(0, 2)`. -/
def pair02 : Diagram (2 * 2) :=
  ⟨Equiv.swap 0 2, by decide⟩

/-! ### Arcs, boundary components and genus -/

example : crossing.arcCount = 2 := by decide
example : crossing.arcCount ≠ 1 := by decide
example : single.arcCount = 1 := by decide
example : empty3.arcCount = 0 := by decide

example : crossing.boundaryPerm 0 = 3 := by decide
example : nested.boundaryPerm 0 = 0 := by decide
example : crossing.boundaryPerm ≠ 1 := by decide

example : crossing.boundaryCount = 1 := by decide
example : nested.boundaryCount = 3 := by decide
example : single.boundaryCount = 2 := by decide

example : crossing.genus = 1 := by decide
example : nested.genus = 0 := by decide
example : single.genus = 0 := by decide
example : empty3.genus = 0 := by decide
example : crossing.genus ≠ 0 := by decide

/-! ### Arc-length and stack-length conditions -/

example : crossing.IsArcAt 0 2 := by decide
example : ¬ crossing.IsArcAt 0 3 := by decide
example : ¬ crossing.IsArcAt 2 0 := by decide
example : ¬ crossing.IsArcAt 1 7 := by decide

example : crossing.HasMinArcLength 2 := by decide
example : ¬ crossing.HasMinArcLength 3 := by decide
example : ¬ nested.HasMinArcLength 2 := by decide

example : nested.HasMinStackLength 2 := by decide
example : ¬ nested.HasMinStackLength 3 := by decide
example : ¬ crossing.HasMinStackLength 2 := by decide
example : crossing.HasMinStackLength 1 := by decide
example : empty3.HasMinStackLength 5 := by decide

example : nested.IsStructure 1 2 := by decide
example : ¬ nested.IsStructure 2 2 := by decide
example : ¬ crossing.IsStructure 1 2 := by decide

/-! ### Linear chord diagrams and shapes -/

example : MetaMathlibExt.IsLinearChordDiagram 2 crossing.1 := by decide
example : ¬ MetaMathlibExt.IsLinearChordDiagram 2 pair02.1 := by decide

example : crossing.IsShape := by decide
example : ¬ nested.IsShape := by decide
example : ¬ pair02.IsShape := by decide

/-! ### Counts and generating functions -/

example : structureCount 1 1 1 4 2 = 1 := by decide +kernel
example : structureCount 0 1 1 4 2 = 2 := by decide +kernel
example : structureCount 0 1 2 4 2 = 1 := by decide +kernel
example : structureCount 0 2 1 4 2 = 0 := by decide +kernel
example : structureCount 1 1 1 4 1 = 0 := by decide +kernel
example : structureCount 0 1 1 3 1 = 3 := by decide +kernel
example : structureCount 0 2 1 3 1 = 1 := by decide +kernel

example : structureCount 1 1 1 1 2 = 0 := structureCount_eq_zero_of_lt (by norm_num)

example : MvPowerSeries.coeff (Finsupp.single 0 4 + Finsupp.single 1 2) (genFun 1 1 1) = 1 := by
  rw [coeff_genFun]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num [show structureCount 1 1 1 4 2 = 1 by decide +kernel]

example : MvPowerSeries.coeff (Finsupp.single 0 4 + Finsupp.single 1 1) (genFun 1 1 1) = 0 := by
  rw [coeff_genFun]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num [show structureCount 1 1 1 4 1 = 0 by decide +kernel]

example : MvPowerSeries.constantCoeff (genFun 0 2 3) = 1 := by
  simp [constantCoeff_genFun]

example : MvPowerSeries.constantCoeff (genFun 2 1 1) = 0 := by
  simp [constantCoeff_genFun]

example : structureCount 0 4 2 0 0 = 1 := by simp [structureCount_zero_zero]
example : structureCount 1 4 2 0 0 = 0 := by simp [structureCount_zero_zero]

example : shapeCount 1 2 = 1 := by decide +kernel
example : shapeCount 0 2 = 0 := by decide +kernel
example : shapeCount 0 1 = 0 := by decide +kernel

example : chordCount 1 2 = 1 := by decide +kernel
example : chordCount 0 2 = 2 := by decide +kernel
example : chordCount 0 1 = 1 := by decide +kernel

example : PowerSeries.coeff 2 (shapeSeries 1) = 1 := by
  rw [shapeSeries, PowerSeries.coeff_mk]
  norm_num [show shapeCount 1 2 = 1 by decide +kernel]

example : PowerSeries.coeff 2 (shapeSeries 0) = 0 := by
  rw [shapeSeries, PowerSeries.coeff_mk]
  norm_num [show shapeCount 0 2 = 0 by decide +kernel]

example : PowerSeries.coeff 2 (chordSeries 0) = 2 := by
  rw [chordSeries, PowerSeries.coeff_mk]
  norm_num [show chordCount 0 2 = 2 by decide +kernel]

example : PowerSeries.coeff 2 (chordSeries 1) = 1 := by
  rw [chordSeries, PowerSeries.coeff_mk]
  norm_num [show chordCount 1 2 = 1 by decide +kernel]

/-! ### The polynomials `𝐀`, `𝐁` and the discriminant -/

example : MvPolynomial.aeval ![(2 : ℚ), 3] arcMonomial = 12 := by
  simp [arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(2 : ℚ), 1] (polyA 2) = 13 := by
  simp [polyA, arcMonomial]
  norm_num

example : polyA 1 = 1 := by
  simp [polyA]

example : polyA 2 ≠ 1 := by
  intro h
  have := congrArg (MvPolynomial.aeval ![(2 : ℚ), 1]) h
  simp [polyA, arcMonomial] at this
  norm_num at this

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (polyB 2 1) = 3 / 4 := by
  simp [polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (polyB 1 1) = 1 / 2 := by
  simp [polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 3 : ℝ), 1] (discriminant 1 1) = 0 := by
  simp [discriminant, polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 2 : ℝ), 1] (discriminant 1 1) = -3 / 4 := by
  simp [discriminant, polyB, polyA, arcMonomial]
  norm_num

/-! ### The substitution arguments -/

private theorem constantCoeff_coe (p : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin 2) ℚ) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  rfl

private theorem constantCoeff_arcMonomial : MvPolynomial.constantCoeff arcMonomial = 0 := by
  simp [arcMonomial]

example : MvPowerSeries.constantCoeff (shapeArgument 3 2) = 0 :=
  constantCoeff_shapeArgument 3 (by norm_num)

example : PowerSeries.HasSubst (shapeArgument 3 2) :=
  hasSubst_shapeArgument 3 (by norm_num)

example :
    shapeArgument 1 1 *
        (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
          ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
            (genFun 0 1 1 ^ 2 - 1)) =
      ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
        genFun 0 1 1 ^ 2 := by
  have h : MvPowerSeries.constantCoeff
      (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
        ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
          (genFun 0 1 1 ^ 2 - 1)) ≠ 0 := by
    simp [constantCoeff_coe, constantCoeff_arcMonomial, constantCoeff_genFun]
  rw [shapeArgument, mul_assoc, MvPowerSeries.inv_mul_cancel _ h, mul_one]

example : MvPowerSeries.constantCoeff (shapeArgument 1 0) = 1 := by
  simp [shapeArgument, constantCoeff_coe, constantCoeff_arcMonomial, constantCoeff_genFun]

example : MvPowerSeries.constantCoeff (chordArgument 2 1) = 0 :=
  constantCoeff_chordArgument 2 (by norm_num)

example : PowerSeries.HasSubst (chordArgument 2 1) :=
  hasSubst_chordArgument 2 (by norm_num)

example :
    chordArgument 1 1 * ((polyB 1 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      ((arcMonomial ^ 1 * polyA 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
  have h : MvPowerSeries.constantCoeff
      ((polyB 1 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    simp [constantCoeff_coe, polyB, polyA]
  rw [chordArgument, mul_assoc, MvPowerSeries.inv_mul_cancel _ h, mul_one]

example : MvPowerSeries.constantCoeff (chordArgument 1 0) = 1 / 2 := by
  simp [chordArgument, constantCoeff_coe, polyA, polyB, constantCoeff_arcMonomial]
  norm_num

/-! ### The coefficients `κ_g(n)` and the closed forms -/

example : kappa 1 2 = 1 := by decide +kernel
example : kappa 1 3 = 0 := by decide +kernel
example : kappa 2 4 = 21 := by decide +kernel
example : kappa 2 5 = 105 := by decide +kernel
example : kappa 2 3 = 0 := by decide +kernel
example : kappa 2 6 = 0 := by decide +kernel
example : kappa 3 7 = 18018 := by decide +kernel
example : kappa 0 2 = 0 := by decide +kernel

example : kappa 4 7 = 0 := kappa_eq_zero_of_lt (by norm_num)
example : kappa 4 12 = 0 := kappa_eq_zero_of_le (by norm_num)
example : 0 < kappa 5 12 := kappa_pos (by norm_num) (by norm_num) (by norm_num)
example : 0 ≤ kappa 7 3 := kappa_nonneg 7 3

example : PowerSeries.coeff 2 centralBinomSeries = 6 := by
  rw [centralBinomSeries, PowerSeries.coeff_mk]
  norm_num [show Nat.centralBinom 2 = 6 by decide]

example : PowerSeries.coeff 2 centralBinomSeries ≠ 16 := by
  rw [centralBinomSeries, PowerSeries.coeff_mk]
  norm_num [show Nat.centralBinom 2 = 6 by decide]

example : chordFormula 1 = PowerSeries.X ^ 2 * centralBinomSeries ^ 5 := by
  simp [chordFormula, show kappa 1 2 = 1 by decide +kernel]

example : chordFormula 0 = 0 := by
  simp [chordFormula]

example : shapeFormula 1 = Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 3 := by
  simp [shapeFormula, show kappa 1 2 = 1 by decide +kernel]

example : (shapeFormula 1).eval 1 = 8 := by
  simp [shapeFormula, show kappa 1 2 = 1 by decide +kernel]
  norm_num

example : shapeFormula 0 = 0 := by
  simp [shapeFormula]

/-! ### Coefficient and value maps -/

example : coeffAt 0 1 1 2 2 = 3 := by
  simp only [coeffAt, Finset.sum_range_succ, Finset.sum_range_zero,
    show structureCount 0 1 1 2 0 = 1 by decide +kernel,
    show structureCount 0 1 1 2 1 = 1 by decide +kernel,
    show structureCount 0 1 1 2 2 = 0 by decide +kernel]
  norm_num

example : coeffAt 0 2 1 2 2 = 1 := by
  simp only [coeffAt, Finset.sum_range_succ, Finset.sum_range_zero,
    show structureCount 0 2 1 2 0 = 1 by decide +kernel,
    show structureCount 0 2 1 2 1 = 0 by decide +kernel,
    show structureCount 0 2 1 2 2 = 0 by decide +kernel]
  norm_num

example : genFunValue 0 1 1 0 5 = 1 := by
  rw [genFunValue, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp [coeffAt, structureCount_zero_zero]

example : genFunValue 1 1 1 0 5 = 0 := by
  rw [genFunValue, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp [coeffAt, structureCount_zero_zero]

/-! ### The singularity `ρ` and the constants `μ`, `σ²` for `λ = r = 1` -/

private theorem aeval_discriminant_one_one (x y : ℝ) :
    MvPolynomial.aeval ![x, y] (discriminant 1 1) = (1 - x) ^ 2 - 4 * x ^ 2 * y := by
  simp [discriminant, polyB, polyA, arcMonomial]
  ring

/-- For `λ = r = 1` and `y > 0`, `ρ(y) = 1 / (1 + 2√y)`. -/
private theorem rho_one_one {y : ℝ} (hy : 0 < y) : rho 1 1 y = 1 / (1 + 2 * Real.sqrt y) := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hss : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy.le).symm
  have hx1 : 0 < 1 + 2 * Real.sqrt y := by positivity
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [aeval_discriminant_one_one]
    nth_rewrite 3 [hss]
    field_simp
    ring
  · rintro x ⟨hx, h⟩
    rw [aeval_discriminant_one_one] at h
    nth_rewrite 1 [hss] at h
    have hfac : (1 - x * (1 + 2 * Real.sqrt y)) * (1 - x * (1 - 2 * Real.sqrt y)) = 0 := by
      linear_combination h
    have hge : 1 ≤ x * (1 + 2 * Real.sqrt y) := by
      rcases mul_eq_zero.mp hfac with h1 | h1
      · linarith
      · nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith

example : rho 1 1 1 = 1 / 3 := by
  rw [rho_one_one one_pos, Real.sqrt_one]
  norm_num

example : rho 1 1 (1 / 4) = 1 / 2 := by
  rw [rho_one_one (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : rho 1 1 1 ≠ 1 / 2 := by
  rw [rho_one_one one_pos, Real.sqrt_one]
  norm_num

private theorem theta_one_one : theta 1 1 = fun s => (1 + 2 * Real.exp (s / 2))⁻¹ := by
  funext s
  rw [theta, rho_one_one (Real.exp_pos s), one_div]
  congr 3
  rw [show Real.exp s = Real.exp (s / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

private theorem hasDerivAt_theta (s : ℝ) :
    HasDerivAt (fun s => (1 + 2 * Real.exp (s / 2))⁻¹)
      (-Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2) s := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s :=
    ((hasDerivAt_id' s).div_const 2).exp
  have := ((he.const_mul 2).const_add 1).inv (by positivity)
  convert this using 1
  ring

private theorem deriv_theta : deriv (theta 1 1) =
    fun s => -Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2 := by
  rw [theta_one_one]
  funext s
  exact (hasDerivAt_theta s).deriv

private theorem deriv_deriv_theta_zero : deriv (deriv (theta 1 1)) 0 = 1 / 54 := by
  rw [deriv_theta]
  have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (0 / 2) * (1 / 2)) 0 :=
    ((hasDerivAt_id' 0).div_const 2).exp
  have hd : HasDerivAt (fun s : ℝ => (1 + 2 * Real.exp (s / 2)) ^ 2)
      (2 * (1 + 2 * Real.exp (0 / 2)) ^ 1 * (2 * (Real.exp (0 / 2) * (1 / 2)))) 0 :=
    ((he.const_mul 2).const_add 1).pow 2
  have hn : HasDerivAt (fun s : ℝ => -Real.exp (s / 2)) (-(Real.exp (0 / 2) * (1 / 2))) 0 :=
    he.neg
  have := hn.div hd (by positivity)
  rw [show (fun s : ℝ => -Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2) =
    (fun s : ℝ => -Real.exp (s / 2)) / (fun s : ℝ => (1 + 2 * Real.exp (s / 2)) ^ 2) from rfl,
    this.deriv]
  simp
  norm_num

example : theta 1 1 0 = 1 / 3 := by
  rw [theta, Real.exp_zero, rho_one_one one_pos, Real.sqrt_one]
  norm_num

example : arcMean 1 1 = 1 / 3 := by
  rw [arcMean, deriv_theta, theta_one_one]
  simp
  norm_num

example : arcVariance 1 1 = 1 / 18 := by
  rw [arcVariance, deriv_deriv_theta_zero, deriv_theta, theta_one_one]
  simp
  norm_num

example : arcVariance 1 1 ≠ 0 := by
  rw [arcVariance, deriv_deriv_theta_zero, deriv_theta, theta_one_one]
  simp
  norm_num

/-! ### The distribution function of the normalized number of arcs -/

private theorem sqrt_two_mul_half : Real.sqrt ((2 : ℕ) * (1 / 2 : ℝ)) = 1 := by
  norm_num

private theorem normalizedArcCDF_example (t : ℝ) :
    normalizedArcCDF 0 1 1 2 0 (1 / 2) t =
      ((if (0 : ℝ) < t then 1 else 0) + (if (1 : ℝ) < t then 1 else 0)) / 2 := by
  rw [normalizedArcCDF, Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sqrt_two_mul_half,
    show structureCount 0 1 1 2 0 = 1 by decide +kernel,
    show structureCount 0 1 1 2 1 = 1 by decide +kernel,
    show structureCount 0 1 1 2 2 = 0 by decide +kernel]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) (1 / 2) = 1 / 2 := by
  rw [normalizedArcCDF_example]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) 2 = 1 := by
  rw [normalizedArcCDF_example]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) 0 = 0 := by
  rw [normalizedArcCDF_example]
  norm_num

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructures
