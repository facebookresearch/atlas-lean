/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.InputOutput.DistortionBottlenecks.Model
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Log-distortion derivatives of the labor and efficiency wedges -/

@[expose] public section

namespace Domains.Economics.InputOutput.DistortionBottlenecks

open Matrix

variable {ι : Type*} [DecidableEq ι]

/-- Vary one log distortion, keeping all other distortions and the network fixed.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Proposition 5. -/
noncomputable def logShock (φ : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  Function.update φ i (Real.exp t)

private theorem logShock_base (φ : ι → ℝ) (i : ι) (hi : 0 < φ i) :
    logShock φ i (Real.log (φ i)) = φ := by
  rw [logShock, Real.exp_log hi, Function.update_eq_self]

variable [Fintype ι]

private theorem salesMatrix_logShock (E : Economy ι) (φ : ι → ℝ) (i : ι) (t : ℝ) :
    salesMatrix E (logShock φ i t) = salesMatrix E φ +
      (Real.exp (-t) - (φ i)⁻¹) • single i i (1 : ℝ) := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k
    simp [salesMatrix, logShock, Real.exp_neg, single, smul_eq_mul]
  · subst j
    simp [salesMatrix, logShock, single, Ne.symm hk]
  · subst k
    simp [salesMatrix, logShock, single, hj, Ne.symm hj]
  · simp [salesMatrix, logShock, diagonal_apply, single, hj, Ne.symm hj]

private theorem wage_logShock (E : Economy ι) (k φ : ι → ℝ) (kC : ℝ) (i : ι) (t : ℝ) :
    logRealWage E k kC (logShock φ i t) =
      logRealWage E k kC φ + influence E i * (t - Real.log (φ i)) := by
  have hvec : (fun j => Real.log (logShock φ i t j)) =
      (fun j => Real.log (φ j)) + Pi.single i (t - Real.log (φ i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [logShock, Real.log_exp]
    · simp [logShock, hj]
  rw [logRealWage, hvec, dotProduct_add, dotProduct_single, logRealWage]
  ring

section MatrixCalculus

noncomputable local instance : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
noncomputable local instance : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
local instance : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _

private theorem inverse_path {M : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (h : HasDerivAt M D t) (hM : IsUnit (M t)) :
    HasDerivAt (fun u => (M u)⁻¹) (-((M t)⁻¹ * D * (M t)⁻¹)) t := by
  let u := hM.unit
  have hu : (u : Matrix ι ι ℝ) = M t := hM.unit_spec
  have huv : (↑u⁻¹ : Matrix ι ι ℝ) = (M t)⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  have hh := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu, huv] at hh
  have hfn : (fun x => (M x)⁻¹) = Ring.inverse ∘ M := by
    funext x
    exact Matrix.nonsing_inv_eq_ringInverse (M x)
  rw [hfn]
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply] using! hh.comp_hasDerivAt t h

private noncomputable def evaluate (a v : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  (show Matrix ι ι ℝ →ₗ[ℝ] ℝ from {
    toFun := fun A => a ⬝ᵥ (A *ᵥ v)
    map_add' := fun A B => by rw [add_mulVec, dotProduct_add]
    map_smul' := fun c A => by rw [smul_mulVec, dotProduct_smul]; rfl
  }).toContinuousLinearMap

private theorem evaluate_rank_one (a v : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) :
    evaluate a v (A * single i i (1 : ℝ) * A) = (a ᵥ* A) i * (A *ᵥ v) i := by
  change a ⬝ᵥ ((A * single i i (1 : ℝ) * A) *ᵥ v) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, single_mulVec_eq,
    one_mul, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_comm]

/-- The level derivative of the labor wedge in one log distortion equals the supply
bottleneck times the corrected demand bottleneck, divided by that distortion.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, Proposition 5 and Eqs. (21)–(22).

The derivative is derived here using the inverse derivative and the single diagonal perturbation. -/
theorem hasDerivAt_laborWedge (E : Economy ι) (φ : ι → ℝ) (i : ι)
    (hi : 0 < φ i) (hM : IsUnit (salesMatrix E φ)) :
    HasDerivAt (fun t => laborWedge E (logShock φ i t))
      ((φ i)⁻¹ * supply E φ i * demand E φ i) (Real.log (φ i)) := by
  let t₀ := Real.log (φ i)
  let P := single i i (1 : ℝ)
  have hscalar : HasDerivAt (fun t : ℝ => Real.exp (-t) - (φ i)⁻¹) (-(φ i)⁻¹) t₀ := by
    have h := ((Real.hasDerivAt_exp (-t₀)).comp t₀ (hasDerivAt_id t₀).neg).sub_const (φ i)⁻¹
    simpa only [Function.comp_apply, t₀, Real.exp_neg, Real.exp_log hi, mul_neg, mul_one] using h
  have hs : HasDerivAt (fun t => salesMatrix E (logShock φ i t)) (-(φ i)⁻¹ • P) t₀ := by
    simp_rw [salesMatrix_logShock]
    exact (hscalar.smul_const P).const_add (salesMatrix E φ)
  have hbase : logShock φ i t₀ = φ := logShock_base φ i hi
  have hinv := inverse_path hs (by rw [hbase]; exact hM)
  rw [hbase] at hinv
  let B := (salesMatrix E φ)⁻¹
  have h := (evaluate E.α E.v).hasFDerivAt.comp_hasDerivAt t₀ hinv
  change HasDerivAt (fun t => laborWedge E (logShock φ i t))
    (evaluate E.α E.v (-(B * (-(φ i)⁻¹ • P) * B))) t₀ at h
  have hEval : evaluate E.α E.v (-(B * (-(φ i)⁻¹ • P) * B)) =
      (φ i)⁻¹ * supply E φ i * demand E φ i := by
    rw [mul_smul_comm, smul_mul_assoc, neg_smul, neg_neg,
      ContinuousLinearMap.map_smul, smul_eq_mul, evaluate_rank_one]
    unfold supply demand B
    ring
  rw [hEval] at h
  exact h

end MatrixCalculus

/-- **Supply and demand bottleneck measures.** At every Cobb–Douglas state with an
invertible sales system, the log labor wedge's derivative in log distortion `i` is
`χ = φᵢ⁻¹ Λ⁻¹ bˢᵢ bᴰᵢ`, and the derivative of log aggregate efficiency is `βᵢ - χ`.
Derivatives vary that log coordinate only. The state's accounting identities give the
positive labor wedge and identify the functions with the equilibrium aggregates.

Source: S. Bigio and J. La'O, [*Distortions in production networks*](https://doi.org/10.1093/qje/qjaa018), April 22, 2020 working paper, §5.2, Proposition 5 (pp. 23–24).

The proof uses the corrected column in Eq. (22) and the unit-productivity relative-price system. -/
theorem supply_demand_bottleneck_measures {E : Economy ι} {φ k : ι → ℝ} {kC : ℝ}
    (s : Accounts E φ k kC) (hM : IsUnit (salesMatrix E φ)) (i : ι) :
    let χ := (φ i)⁻¹ * (laborWedge E φ)⁻¹ * supply E φ i * demand E φ i
    HasDerivAt (fun t => Real.log (laborWedge E (logShock φ i t))) χ (Real.log (φ i)) ∧
    HasDerivAt (fun t => logEfficiency E k kC (logShock φ i t))
      (influence E i - χ) (Real.log (φ i)) := by
  dsimp only
  have hpos : 0 < laborWedge E φ := by
    rw [laborWedge_eq_accounts s hM]
    exact div_pos (mul_pos s.wage_pos s.labor_pos) s.consumption_pos
  have hl := hasDerivAt_laborWedge E φ i (s.distortion_pos i) hM
  have hlog := hl.log (by rw [logShock_base φ i (s.distortion_pos i)]; exact hpos.ne')
  rw [logShock_base φ i (s.distortion_pos i)] at hlog
  have hlog' : HasDerivAt (fun t => Real.log (laborWedge E (logShock φ i t)))
      ((φ i)⁻¹ * (laborWedge E φ)⁻¹ * supply E φ i * demand E φ i) (Real.log (φ i)) := by
    convert hlog using 1
    ring
  refine ⟨hlog', ?_⟩
  have hw : HasDerivAt (fun t => logRealWage E k kC (logShock φ i t))
      (influence E i) (Real.log (φ i)) := by
    simp_rw [wage_logShock]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (Real.log (φ i))).sub_const (Real.log (φ i))).const_mul
        (influence E i)).const_add (logRealWage E k kC φ)
  exact hw.sub hlog'

end Domains.Economics.InputOutput.DistortionBottlenecks
