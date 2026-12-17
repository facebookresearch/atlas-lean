/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reproduction number with treatment and relapse cycling

For the matrices in `reproductionNumber`, new infections enter only the first compartment.
A single cofactor therefore suffices to compute the nonzero candidate eigenvalue. Expanding
the transfer determinant in two ways gives the cycle and positive-denominator expressions.
The comparisons below concern the matrices, not the dynamics of the nonlinear system.
-/

@[expose] public section

namespace WantedExt.Biology.OpioidUseDisorderReproductionWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped NNReal

/-- Nonnegative recruitment, transmission, mortality, treatment, recovery and relapse
rates, and the treatment saturation constant, in the illicit opioid use disorder model. -/
structure Parameters where
  Λ : ℝ≥0
  β : ℝ≥0
  μ : ℝ≥0
  δ : ℝ≥0
  η1 : ℝ≥0
  η2 : ℝ≥0
  η3 : ℝ≥0
  ω : ℝ≥0
  κ : ℝ≥0
  ρ : ℝ≥0
  α1 : ℝ≥0
  α2 : ℝ≥0
  ε : ℝ≥0

/-- The new-infection vector field `ℱ` in compartment order `(I, T, R, S)`:
`ℱ(I, T, R, S) = (β S I / N, 0, 0, 0)`, where `N = I + T + R + S`. -/
noncomputable def newInfectionField (p : Parameters) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let N := x 0 + x 1 + x 2 + x 3
  ![(p.β : ℝ) * x 3 * x 0 / N, 0, 0, 0]

/-- The net-transfer vector field `𝒱` in compartment order `(I, T, R, S)`, with components
`H + (ω + μ + δ) I - α1 R - α2 R I / N - κ T`, `(κ + ρ + μ) T - H`,
`(α1 + μ) R + α2 R I / N - ω I - ρ T` and `β S I / N + μ S - Λ`, where `N = S + I + T + R` and
`H = (η1 I + η2 (R / N) I + η3 (S / N) I) / (1 + ε T)`; the model is `x' = ℱ x - 𝒱 x`. -/
noncomputable def transferField (p : Parameters) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let I := x 0
  let T := x 1
  let R := x 2
  let S := x 3
  let N := S + I + T + R
  let H := ((p.η1 : ℝ) * I + p.η2 * (R / N) * I + p.η3 * (S / N) * I) /
    (1 + (p.ε : ℝ) * T)
  ![H + ((p.ω : ℝ) + p.μ + p.δ) * I - p.α1 * R - p.α2 * R * I / N - p.κ * T,
    ((p.κ : ℝ) + p.ρ + p.μ) * T - H,
    ((p.α1 : ℝ) + p.μ) * R + p.α2 * R * I / N - p.ω * I - p.ρ * T,
    (p.β : ℝ) * S * I / N + p.μ * S - p.Λ]

/-- The disorder-free equilibrium in `(I, T, R, S)` order. In `(S, I, T, R)` order
the same equilibrium is `(Λ / μ, 0, 0, 0)`. -/
noncomputable def disorderFreeEquilibrium (p : Parameters) : Fin 4 → ℝ :=
  ![0, 0, 0, (p.Λ : ℝ) / p.μ]

/-- The matrix `F = diag(β, 0, 0)`, with rows and columns in compartment order `(I, T, R)`.
As `reproductionNumber` states, it is the new-infection Jacobian at a positive disorder-free
equilibrium. Only `β S I / N` counts as a new infection. -/
def newInfectionMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(p.β : ℝ), 0, 0]

/-- The matrix
`V = [[μ + δ + η1 + η3 + ω, -κ, -α1], [-(η1 + η3), κ + ρ + μ, 0], [-ω, -ρ, α1 + μ]]`,
with rows and columns in compartment order `(I, T, R)`. As `reproductionNumber` states, it is
the Jacobian of the net transfers other than new infections at a positive disorder-free
equilibrium. -/
def transferMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(p.μ : ℝ) + p.δ + p.η1 + p.η3 + p.ω, -(p.κ : ℝ), -(p.α1 : ℝ);
     -((p.η1 : ℝ) + p.η3), (p.κ : ℝ) + p.ρ + p.μ, 0;
     -(p.ω : ℝ), -(p.ρ : ℝ), (p.α1 : ℝ) + p.μ]

private noncomputable def exitT (p : Parameters) : ℝ := (p.κ : ℝ) + p.ρ + p.μ

private noncomputable def exitR (p : Parameters) : ℝ := (p.α1 : ℝ) + p.μ

private noncomputable def cycleDen (p : Parameters) : ℝ :=
  exitT p * exitR p * ((p.μ : ℝ) + p.δ) + p.μ *
    (((p.η1 : ℝ) + p.η3) * ((p.μ : ℝ) + p.ρ + p.α1) + p.ω * exitT p)

private lemma den_pos (p : Parameters) (hμ : 0 < p.μ) : 0 < cycleDen p := by
  have hm := NNReal.coe_pos.mpr hμ
  unfold cycleDen exitT exitR
  positivity

private lemma det_transfer (p : Parameters) : (transferMatrix p).det = cycleDen p := by
  rw [Matrix.det_fin_three]
  simp [transferMatrix, cycleDen, exitT, exitR]
  ring

-- The last two rows of the next-generation matrix vanish. Only its leading entry
-- can contribute to the spectral radius, including when transmission is zero.
private lemma radius (p : Parameters) (hμ : 0 < p.μ) :
    R0 (newInfectionMatrix p) (transferMatrix p) =
      (p.β : ℝ) * exitT p * exitR p / cycleDen p := by
  let K := (newInfectionMatrix p * (transferMatrix p)⁻¹).map (algebraMap ℝ ℂ)
  let r := (p.β : ℝ) * exitT p * exitR p / cycleDen p
  have first : K 0 0 = (r : ℂ) := by
    simp only [K, Matrix.map_apply, newInfectionMatrix, Matrix.diagonal_mul, Matrix.inv_def,
      Ring.inverse_eq_inv, det_transfer, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_three]
    simp [transferMatrix, r, exitT, exitR, div_eq_mul_inv]
    ring
  have lower (j : Fin 3) : K 1 j = 0 ∧ K 2 j = 0 := by
    simp [K, newInfectionMatrix, Matrix.diagonal_mul]
  have spec : spectrum ℂ K = {(r : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply, first, (lower 0).1, (lower 0).2, (lower 1).1,
      (lower 1).2, (lower 2).1, (lower 2).2, sub_eq_zero]
  have hr : 0 ≤ r := by
    have hd := den_pos p hμ
    unfold r exitT exitR
    positivity
  change (spectralRadius ℂ K).toReal = r
  rw [spectralRadius_eq_of_unital, spec, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr]

/-- Positive natural mortality makes all three exit rates positive and the sum of the
three return probabilities strictly less than one. The next-generation spectral radius
can thus be evaluated either by the return cycles or by the transfer determinant. -/
theorem relapseCycleFormula (p : Parameters) (hμ : 0 < p.μ) :
    let β : ℝ := p.β
    let μ : ℝ := p.μ
    let δ : ℝ := p.δ
    let η1 : ℝ := p.η1
    let η3 : ℝ := p.η3
    let ω : ℝ := p.ω
    let κ : ℝ := p.κ
    let ρ : ℝ := p.ρ
    let α1 : ℝ := p.α1
    let D := μ + δ + η1 + η3 + ω
    let b := κ + ρ + μ
    let c := α1 + μ
    let r1 := (η1 + η3) / D * (κ / b)
    let r2 := ω / D * (α1 / c)
    let r3 := (η1 + η3) / D * (ρ / b) * (α1 / c)
    let number := R0 (newInfectionMatrix p) (transferMatrix p)
    0 < D ∧ 0 < b ∧ 0 < c ∧ 0 < 1 - r1 - r2 - r3 ∧
    number = β / D * (1 / (1 - r1 - r2 - r3)) ∧
    number = β * b * c /
      (b * c * (μ + δ) + μ * ((η1 + η3) * (μ + ρ + α1) + ω * b)) := by
  intro β μ δ η1 η3 ω κ ρ α1 D b c r1 r2 r3 number
  have hm : 0 < μ := NNReal.coe_pos.mpr hμ
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd := den_pos p hμ
  have residual : 1 - r1 - r2 - r3 = cycleDen p / (D * b * c) := by
    unfold r1 r2 r3
    field_simp
    change _ = b * c * (μ + δ) + μ * ((η1 + η3) * (μ + ρ + α1) + ω * b)
    unfold D b c
    ring
  refine ⟨hD, hb, hc, ?_, ?_, radius p hμ⟩
  · rw [residual]
    exact div_pos hd (mul_pos (mul_pos hD hb) hc)
  · have eq : number = β * b * c / cycleDen p := radius p hμ
    rw [eq, residual]
    field_simp

/-- The matrix reproduction number ignores contact-driven treatment and relapse and
treatment saturation. It is nonincreasing in the two other treatment rates, spontaneous
recovery and excess mortality, and strictly increasing in transmission. -/
theorem relapseRateComparison (p : Parameters) (hμ : 0 < p.μ) :
    let number := fun q : Parameters => R0 (newInfectionMatrix q) (transferMatrix q)
    (∀ η2 α2 ε : ℝ≥0, number { p with η2 := η2, α2 := α2, ε := ε } = number p) ∧
    Antitone (fun η1 : ℝ≥0 => number { p with η1 := η1 }) ∧
    Antitone (fun η3 : ℝ≥0 => number { p with η3 := η3 }) ∧
    Antitone (fun ω : ℝ≥0 => number { p with ω := ω }) ∧
    Antitone (fun δ : ℝ≥0 => number { p with δ := δ }) ∧
    StrictMono (fun β : ℝ≥0 => number { p with β := β }) := by
  intro number
  have hm := NNReal.coe_pos.mpr hμ
  have hb : 0 < exitT p := by unfold exitT; positivity
  have hc : 0 < exitR p := by unfold exitR; positivity
  have hn : 0 ≤ (p.β : ℝ) * exitT p * exitR p := by positivity
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x y h
    simp (disch := exact hμ) only [number, radius]
  · apply div_le_div_of_nonneg_left hn (den_pos {p with η1 := x} hμ)
    dsimp only [cycleDen, exitT, exitR]
    gcongr
  · apply div_le_div_of_nonneg_left hn (den_pos {p with η3 := x} hμ)
    dsimp only [cycleDen, exitT, exitR]
    gcongr
  · apply div_le_div_of_nonneg_left hn (den_pos {p with ω := x} hμ)
    dsimp only [cycleDen, exitT, exitR]
    gcongr
  · apply div_le_div_of_nonneg_left hn (den_pos {p with δ := x} hμ)
    dsimp only [cycleDen, exitT, exitR]
    gcongr
  · exact (div_lt_div_iff_of_pos_right (den_pos p hμ)).mpr
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.mpr h) hb) hc)

end WantedExt.Biology.OpioidUseDisorderReproductionWanted
