/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LyapunovStability

/-!
# SVEIR model with saturating fomite transmission

The variables `S`, `E`, `I`, `V` count susceptible, exposed, infectious and vaccinated hosts.
`C` is an environmental concentration, produced by infectious hosts and decaying at rate `ω`.
The recovered class does not feed back into these five equations and is omitted.

## Conventions

The Hill exponent `n` is a positive natural number. The half-saturation constant `κ` has the
same units as `C`. The rational response on real inputs is used for two-sided derivatives at
zero. For `C ≥ 0` and `κ > 0` its denominator is positive. The source takes the rates to be
positive, `0 < p < 1`, `β₂ ≤ β₁`, and `α₂ ≤ α₁`. The solution predicate records the
ODEs. Each result takes only the hypotheses it needs, so the no-vaccination case allows `σ = 0`.

The matrix formulas use coordinates `(E, I, C)`, with new exposures in `E` and shedding treated
as a transfer. They are defined for all `Parameters`. Their interpretation as a disease-free
linearization uses `n > 0` and `κ > 0` (`hasFDerivAt_infected`, `hasFDerivAt_dfe`), with the
nonzero demographic denominator from `isSolution_const_iff` for the equilibrium. The full
Jacobian is block lower triangular in order `(E, I, C, S, V)`: the cross block from infected
variables to `(S, V)` need not vanish.

## Main definitions

* `Parameters`: the exponent and real parameters of the model.
* `hill`, `hillSlopeAtZero`: the dose response and its slope at zero.
* `IsSolution`, `vectorField`: the solution predicate and its vector field.
* `demographicDenominator`, `S₀`, `V₀`, `diseaseFreeState`: disease-free quantities.
* `directExposureCoefficient`, `environmentalExposureCoefficient`: the coefficients at the
  disease-free state, before multiplication by the infectious population or the Hill response.
* `Rc`: the control reproduction number, including the environmental term only when `n = 1`.
* `newInfectionMatrix`, `transitionMatrix`: the matrices used to compute `Rc`.
* `jacobianAtDiseaseFree`, `demographicBlock`, `crossBlock`: the full matrix formula and its
  demographic and coupling blocks.

## Main results

* `isSolution_const_iff`: the disease-free constant solution exists and is unique.
* `Rc_eq_R0`: the control reproduction number is the next-generation spectral radius.
* `Rc_zero_vaccination`: setting `σ = 0` gives the basic reproduction number.
* `infected_isHurwitz_iff`, `infected_exists_re_pos_iff`: the infected-block spectral thresholds.
* `jacobian_isHurwitz_iff`, `jacobian_exists_re_pos`: the full Jacobian spectral thresholds.
* `globalSolution_decay`: below threshold, exponential decay for solutions already defined for
  all `t ≥ 0` whose initial state is sufficiently near the disease-free equilibrium.
* `IsSolution.bounds`: both upper bounds of the feasible region propagate on nonnegative paths.

## References

* E. Penitente, U. Foryś and B. Gürbüz, *Global stability and uniform persistence in an epidemic
  model with saturating fomite-mediated transmission*, Ricerche di Matematica (2026), §2,
  Eqs. (1)–(2), Proposition 1 and Appendix A, §3.1, Eqs. (4)–(7), and Propositions 2–3.
  <https://doi.org/10.1007/s11587-026-01159-9> (preprint arXiv:2603.28285).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SVEIRFomite

open Matrix
open scoped ENNReal
open MathlibExt.Biology.Epidemiology

/-- The parameters of the SVEIR fomite model, without positivity or ordering assumptions. -/
structure Parameters where
  /-- Hill exponent. -/
  n : ℕ
  /-- Half-saturation concentration. -/
  κ : ℝ
  /-- Recruitment rate into the susceptible class. -/
  Λ : ℝ
  /-- Natural mortality rate. -/
  μ : ℝ
  /-- Vaccination rate of susceptible hosts. -/
  σ : ℝ
  /-- Rate at which vaccinated hosts leave the vaccinated class. -/
  η : ℝ
  /-- Fraction of vaccinated hosts who become fully immune upon exit. -/
  p : ℝ
  /-- Direct transmission coefficient for susceptible hosts. -/
  β₁ : ℝ
  /-- Direct transmission coefficient for vaccinated hosts. -/
  β₂ : ℝ
  /-- Environmental exposure coefficient for susceptible hosts. -/
  α₁ : ℝ
  /-- Environmental exposure coefficient for vaccinated hosts. -/
  α₂ : ℝ
  /-- Progression rate from exposed to infectious. -/
  ξ : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Disease-induced mortality rate. -/
  d : ℝ
  /-- Environmental shedding rate per infectious host. -/
  φ : ℝ
  /-- Environmental decay rate. -/
  ω : ℝ

/-- The Hill response in Eq. (1), `C^n / (C^n + κ^n)`, models concentrations `C ≥ 0`
with `κ > 0`. The formula extends to real inputs for differentiation at zero. Lean's division
returns zero at a zero denominator; for odd `n` and `κ > 0` the underlying rational
function has a pole at `C = -κ`. -/
noncomputable def hill (P : Parameters) (C : ℝ) : ℝ := C ^ P.n / (C ^ P.n + P.κ ^ P.n)

/-- The Hill slope at zero for a positive exponent and half-saturation constant. -/
noncomputable def hillSlopeAtZero (P : Parameters) : ℝ := if P.n = 1 then 1 / P.κ else 0

/-- The denominator shared by the susceptible and vaccinated disease-free populations. -/
def demographicDenominator (P : Parameters) : ℝ :=
  P.μ * (P.μ + P.η) + P.σ * (P.μ + P.p * P.η)

/-- The susceptible population at the disease-free equilibrium, Eq. (4):
`Λ (μ + η) / (μ (μ + η) + σ (μ + p η))`. -/
noncomputable def S₀ (P : Parameters) : ℝ := P.Λ * (P.μ + P.η) / demographicDenominator P

/-- The vaccinated population at the disease-free equilibrium, Eq. (4):
`Λ σ / (μ (μ + η) + σ (μ + p η))`. -/
noncomputable def V₀ (P : Parameters) : ℝ := P.Λ * P.σ / demographicDenominator P

/-- The coefficient of `I` in the new exposures with `S` and `V` fixed at `S₀` and `V₀`. -/
noncomputable def directExposureCoefficient (P : Parameters) : ℝ :=
  P.β₁ * S₀ P + P.β₂ * V₀ P

/-- The coefficient of the Hill response in the new exposures at `S₀` and `V₀`. -/
noncomputable def environmentalExposureCoefficient (P : Parameters) : ℝ :=
  P.α₁ * S₀ P + P.α₂ * V₀ P

/-- The control reproduction number, Eq. (7). The direct term uses `β₁ S₀ + β₂ V₀`;
the environmental term uses `α₁ S₀ + α₂ V₀` and is included only if `n = 1`. -/
noncomputable def Rc (P : Parameters) : ℝ :=
  P.ξ * directExposureCoefficient P / ((P.ξ + P.μ) * (P.γ + P.d + P.μ)) +
    if P.n = 1 then
      P.ξ * P.φ * environmentalExposureCoefficient P /
        (P.κ * P.ω * (P.ξ + P.μ) * (P.γ + P.d + P.μ))
    else 0

/-- `(S, E, I, V, C)` solves the reduced SVEIR system with Hill response
`C^n / (C^n + κ^n)` for every `t ≥ 0`, with two-sided derivatives and `n > 0`.
The predicate does not impose sign conditions on the real parameters or trajectory. -/
structure IsSolution (P : Parameters) (S E I V C : ℝ → ℝ) : Prop where
  /-- The Hill exponent is at least one. -/
  exponent_pos : 0 < P.n
  /-- Susceptibles are recruited, vaccinated, infected, or returned from the vaccinated class. -/
  hasDerivAt_S : ∀ t, 0 ≤ t → HasDerivAt S
    (P.Λ - P.β₁ * S t * I t - P.σ * S t + (1 - P.p) * P.η * V t -
      P.α₁ * S t * hill P (C t) - P.μ * S t) t
  /-- Exposure comes from direct infection and from fomites, in both host classes. -/
  hasDerivAt_E : ∀ t, 0 ≤ t → HasDerivAt E
    (P.β₁ * S t * I t + P.β₂ * I t * V t - (P.ξ + P.μ) * E t +
      P.α₁ * S t * hill P (C t) + P.α₂ * V t * hill P (C t)) t
  /-- Exposed hosts progress to infectiousness; infectious hosts recover or die. -/
  hasDerivAt_I : ∀ t, 0 ≤ t → HasDerivAt I (P.ξ * E t - (P.γ + P.d + P.μ) * I t) t
  /-- Vaccinated hosts leave by infection, immune maturation or natural mortality. -/
  hasDerivAt_V : ∀ t, 0 ≤ t → HasDerivAt V
    (P.σ * S t - P.β₂ * I t * V t - (P.η + P.μ) * V t - P.α₂ * V t * hill P (C t)) t
  /-- The environmental concentration increases by shedding and decreases by decay. -/
  hasDerivAt_C : ∀ t, 0 ≤ t → HasDerivAt C (P.φ * I t - P.ω * C t) t

variable {P : Parameters}

/-- For `n > 0` and `κ > 0`, the Hill response has derivative `1 / κ` at zero if `n = 1`,
and derivative zero if `n ≥ 2`. -/
theorem hasDerivAt_hill_zero (hn : 0 < P.n) (hκ : 0 < P.κ) :
    HasDerivAt (hill P) (hillSlopeAtZero P) 0 := by
  have hpow := hasDerivAt_pow (𝕜 := ℝ) P.n 0
  have hsum : HasDerivAt (fun x : ℝ => x ^ P.n + P.κ ^ P.n) ((P.n : ℝ) * 0 ^ (P.n - 1)) 0 :=
    hpow.add_const _
  have hd : (0 : ℝ) ^ P.n + P.κ ^ P.n ≠ 0 := by
    simpa [zero_pow hn.ne'] using (pow_pos hκ P.n).ne'
  unfold hill
  convert hpow.div hsum hd using 1
  by_cases h : P.n = 1
  · simp [hillSlopeAtZero, h]
    field_simp
  · have hsub : P.n - 1 ≠ 0 := by omega
    simp [hillSlopeAtZero, h, zero_pow hn.ne', zero_pow hsub]

/-- For a positive Hill exponent and nonzero disease-free denominator, a constant state with
`E = I = C = 0` solves the equations exactly when its susceptible and vaccinated values are
`S₀` and `V₀`. -/
theorem isSolution_const_iff {s v : ℝ} (hn : 0 < P.n) (hD : demographicDenominator P ≠ 0) :
    IsSolution P
      (fun _ => s) (fun _ => 0) (fun _ => 0) (fun _ => v) (fun _ => 0) ↔
      s = S₀ P ∧ v = V₀ P := by
  constructor
  · intro h
    have hs := (h.hasDerivAt_S 0 le_rfl).unique (hasDerivAt_const 0 s)
    have hv := (h.hasDerivAt_V 0 le_rfl).unique (hasDerivAt_const 0 v)
    simp only [hill, zero_pow hn.ne', zero_add, zero_div, mul_zero, zero_mul, sub_zero]
      at hs hv
    constructor
    · rw [S₀, eq_div_iff hD]
      unfold demographicDenominator
      linear_combination -(P.μ + P.η) * hs - ((1 - P.p) * P.η) * hv
    · rw [V₀, eq_div_iff hD]
      unfold demographicDenominator
      linear_combination -P.σ * hs - (P.σ + P.μ) * hv
  · rintro ⟨rfl, rfl⟩
    refine ⟨hn, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
    all_goals
      apply (hasDerivAt_const t _).congr_deriv
      simp only [hill, zero_pow hn.ne', zero_add, zero_div, mul_zero, zero_mul, sub_zero]
    · let D := demographicDenominator P
      change 0 = P.Λ - P.σ * (P.Λ * (P.μ + P.η) / D) + (1 - P.p) * P.η * (P.Λ * P.σ / D) -
        P.μ * (P.Λ * (P.μ + P.η) / D)
      have hD' : D ≠ 0 := hD
      field_simp [hD']
      dsimp [D, demographicDenominator]
      ring
    · unfold S₀ V₀
      ring

/-- With `σ = 0` and `μ, μ + η` nonzero, `Rc` is the basic reproduction number in Eq. (6). -/
theorem Rc_zero_vaccination (hμ : P.μ ≠ 0) (hμη : P.μ + P.η ≠ 0) :
    Rc { P with σ := 0 } =
      P.ξ * P.Λ / (P.μ * (P.ξ + P.μ) * (P.γ + P.d + P.μ)) *
        (P.β₁ + if P.n = 1 then P.α₁ * P.φ / (P.κ * P.ω) else 0) := by
  have hS : S₀ { P with σ := 0 } = P.Λ / P.μ := by
    simp only [S₀, demographicDenominator, zero_mul, add_zero]
    field_simp
  simp only [Rc, directExposureCoefficient, environmentalExposureCoefficient, hS, V₀,
    mul_zero, zero_div, add_zero]
  split_ifs <;> simp only [div_eq_mul_inv, _root_.mul_inv_rev, add_zero] <;> ring

namespace IsSolution

variable {S E I V C : ℝ → ℝ}

/-- On a nonnegative solution, the initial host and environmental upper bounds in `Ω`
remain valid for every `t ≥ 0` when the loss rates and shedding are nonnegative and
`μ, ω > 0`. -/
theorem bounds (h : IsSolution P S E I V C)
    (hμ : 0 < P.μ) (hω : 0 < P.ω) (hγd : 0 ≤ P.γ + P.d) (hpη : 0 ≤ P.p * P.η)
    (hφ : 0 ≤ P.φ)
    (hnn : ∀ s, 0 ≤ s → 0 ≤ S s ∧ 0 ≤ E s ∧ 0 ≤ I s ∧ 0 ≤ V s)
    (hN₀ : S 0 + E 0 + I 0 + V 0 ≤ P.Λ / P.μ) (hC₀ : C 0 ≤ P.φ * P.Λ / (P.ω * P.μ))
    {t : ℝ} (ht : 0 ≤ t) :
    S t + E t + I t + V t ≤ P.Λ / P.μ ∧ C t ≤ P.φ * P.Λ / (P.ω * P.μ) := by
  let N : ℝ → ℝ := fun s => S s + E s + I s + V s
  have hdN (s : ℝ) (hs : 0 ≤ s) : HasDerivAt N
      (P.Λ - P.μ * N s - (P.γ + P.d) * I s - P.p * P.η * V s) s :=
    HasDerivAt.congr_deriv
      ((((h.hasDerivAt_S s hs).add (h.hasDerivAt_E s hs)).add
        (h.hasDerivAt_I s hs)).add (h.hasDerivAt_V s hs)) (by dsimp [N]; ring)
  have hμN : P.μ * (P.Λ / P.μ) = P.Λ := by field_simp
  have hN (s : ℝ) (hs : 0 ≤ s) : N s ≤ P.Λ / P.μ := by
    have hb := le_exp_mul_of_hasDerivWithinAt_Ici (a := P.μ)
      (fun r hr => (HasDerivAt.sub_const (P.Λ / P.μ) (hdN r hr)).hasDerivWithinAt)
      (fun r hr => by
        have ⟨_, _, hI, hV⟩ := hnn r hr
        nlinarith [mul_nonneg hγd hI, mul_nonneg hpη hV]) hs
    have h₀ : N 0 - P.Λ / P.μ ≤ 0 := sub_nonpos.mpr hN₀
    exact sub_nonpos.mp (hb.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h₀))
  have hωC : P.ω * (P.φ * P.Λ / (P.ω * P.μ)) = P.φ * (P.Λ / P.μ) := by field_simp
  have hc := le_exp_mul_of_hasDerivWithinAt_Ici (a := P.ω)
    (fun r hr => HasDerivAt.hasDerivWithinAt
      (HasDerivAt.sub_const (P.φ * P.Λ / (P.ω * P.μ)) (h.hasDerivAt_C r hr)))
    (fun r hr => by
      have ⟨hS, hE, _, hV⟩ := hnn r hr
      have hi : I r ≤ P.Λ / P.μ := by dsimp [N] at hN; linarith [hN r hr]
      linarith [mul_le_mul_of_nonneg_left hi hφ]) ht
  exact ⟨hN t ht, sub_nonpos.mp (hc.trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hC₀)))⟩

end IsSolution

/-! ### The next-generation matrices -/

/-- Formula for the new-infection matrix `F` in coordinates `(E, I, C)`. Only the row for new
exposures is nonzero in general. Its environmental entry uses `hillSlopeAtZero`, which is the
Hill derivative at zero for `n > 0` and `κ > 0`. -/
noncomputable def newInfectionMatrix (P : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, directExposureCoefficient P, environmentalExposureCoefficient P * hillSlopeAtZero P;
    0, 0, 0; 0, 0, 0]

/-- The next-generation transition matrix `V` in coordinates `(E, I, C)`.
Its diagonal entries are loss rates; its negative entries are progression and shedding. -/
def transitionMatrix (P : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.ξ + P.μ, 0, 0; -P.ξ, P.γ + P.d + P.μ, 0; 0, -P.φ, P.ω]

/-- With `S` and `V` fixed at `S₀` and `V₀`, the derivative of the `(E, I, C)` right-hand
sides at zero is `F - V`, where `F` counts new exposures and `V` records all other transfers. -/
theorem hasFDerivAt_infected (hn : 0 < P.n) (hκ : 0 < P.κ) :
    HasFDerivAt (fun x : Fin 3 → ℝ =>
      ![directExposureCoefficient P * x 1 - (P.ξ + P.μ) * x 0 +
        environmentalExposureCoefficient P * hill P (x 2),
        P.ξ * x 0 - (P.γ + P.d + P.μ) * x 1, P.φ * x 1 - P.ω * x 2])
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix P - transitionMatrix P)))
      0 := by
  have h₀ := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (0 : Fin 3 → ℝ)
  have h₁ := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (0 : Fin 3 → ℝ)
  have h₂ := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (0 : Fin 3 → ℝ)
  have hg := (HasDerivAt.hasFDerivAt (hasDerivAt_hill_zero hn hκ)).comp
    (0 : Fin 3 → ℝ) h₂
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · convert ((h₁.const_mul (directExposureCoefficient P)).sub (h₀.const_mul (P.ξ + P.μ))).add
      (hg.const_mul (environmentalExposureCoefficient P)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro x
      simp [newInfectionMatrix, transitionMatrix, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_three, ContinuousLinearMap.toSpanSingleton_apply]
      ring_nf
  · convert (h₀.const_mul P.ξ).sub (h₁.const_mul (P.γ + P.d + P.μ)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro x
      simp [newInfectionMatrix, transitionMatrix, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_three]
      ring
  · convert (h₁.const_mul P.φ).sub (h₂.const_mul P.ω) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro x
      simp [newInfectionMatrix, transitionMatrix, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_three]
      ring

private theorem transfer_isNonsingularMMatrix {a b c k q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hk : 0 ≤ k) (hq : 0 ≤ q) :
    (!![a, 0, 0; -k, b, 0; 0, -q, c] : Matrix (Fin 3) (Fin 3) ℝ).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hk, hq] at hij ⊢
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three] at hz
    have h : (z + a) * (z + b) * (z + c) = 0 := by
      simpa [Matrix.algebraMap_matrix_apply, mul_assoc] using hz
    rcases (mul_eq_zero.mp h) with hab | hc'
    · rcases mul_eq_zero.mp hab with ha' | hb'
      · rw [eq_neg_of_add_eq_zero_left ha']; simpa using ha
      · rw [eq_neg_of_add_eq_zero_left hb']; simpa using hb
    · rw [eq_neg_of_add_eq_zero_left hc']; simpa using hc

private theorem R0_first_row {a b c k q B G : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hR : 0 ≤ k * (B + q * G / c) / (a * b)) :
    NextGenerationMatrix.R0 !![0, B, G; 0, 0, 0; 0, 0, 0]
      !![a, 0, 0; -k, b, 0; 0, -q, c] = k * (B + q * G / c) / (a * b) := by
  have hinv : (!![a, 0, 0; -k, b, 0; 0, -q, c] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ =
      !![a⁻¹, 0, 0; k / (a * b), b⁻¹, 0; k * q / (a * b * c), q / (b * c), c⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_fin_three, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  set r := k * (B + q * G / c) / (a * b) with hr
  have hK : (!![0, B, G; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![a, 0, 0; -k, b, 0; 0, -q, c]⁻¹ =
      !![r, B * b⁻¹ + G * (q / (b * c)), G * c⁻¹; 0, 0, 0; 0, 0, 0] := by
    rw [hinv, Matrix.mul_fin_three]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    have hdiag : B * (k / (a * b)) + G * (k * q / (a * b * c)) = r := by
      rw [hr]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    rw [hdiag]
  have hs : spectrum ℂ ((!![r, B * b⁻¹ + G * (q / (b * c)), G * c⁻¹; 0, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply, mul_eq_zero, sub_eq_zero]
  rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hs,
    Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hR]

/-- The `Rc` formula equals `NextGenerationMatrix.R0` applied to the two matrix formulas
`newInfectionMatrix` and `transitionMatrix`. This algebraic identity does not require `n > 0`;
the model interpretation uses `hasFDerivAt_infected`. -/
theorem Rc_eq_R0 (hκ : 0 < P.κ) (ha : 0 < P.ξ + P.μ) (hb : 0 < P.γ + P.d + P.μ)
    (hω : 0 < P.ω) (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P) :
    Rc P =
      NextGenerationMatrix.R0 (newInfectionMatrix P) (transitionMatrix P) := by
  have hg : 0 ≤ hillSlopeAtZero P := by unfold hillSlopeAtZero; split_ifs <;> positivity
  unfold newInfectionMatrix transitionMatrix
  rw [R0_first_row (k := P.ξ) (q := P.φ) (B := directExposureCoefficient P)
    (G := environmentalExposureCoefficient P * hillSlopeAtZero P) ha hb hω (by positivity)]
  by_cases h : P.n = 1
  · simp [Rc, hillSlopeAtZero, h, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  · simp [Rc, hillSlopeAtZero, h]

private theorem newInfectionMatrix_nonneg (hκ : 0 < P.κ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P) (i j : Fin 3) :
    0 ≤ newInfectionMatrix P i j := by
  have hg : 0 ≤ hillSlopeAtZero P := by unfold hillSlopeAtZero; split_ifs <;> positivity
  have he : 0 ≤ environmentalExposureCoefficient P * hillSlopeAtZero P := mul_nonneg hα hg
  unfold newInfectionMatrix
  fin_cases i <;> fin_cases j
  all_goals first | exact he | simp [hβ]

/-- The matrix `newInfectionMatrix P - transitionMatrix P` is Hurwitz iff `Rc P < 1`.
For `n > 0` and `κ > 0`, `hasFDerivAt_infected` identifies it as the infected derivative. -/
theorem infected_isHurwitz_iff (hκ : 0 < P.κ) (ha : 0 < P.ξ + P.μ) (hb : 0 < P.γ + P.d + P.μ)
    (hω : 0 < P.ω) (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P) :
    (newInfectionMatrix P - transitionMatrix P).IsHurwitz ↔
      Rc P < 1 := by
  rw [Rc_eq_R0 hκ ha hb hω hξ hφ hβ hα]
  exact NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (newInfectionMatrix_nonneg hκ hβ hα)
    (transfer_isNonsingularMMatrix ha hb hω hξ hφ)

/-- The matrix `newInfectionMatrix P - transitionMatrix P` has an eigenvalue with positive
real part iff `Rc P > 1`. For `n > 0` and `κ > 0`, see `hasFDerivAt_infected` for the
identification with the infected derivative. -/
theorem infected_exists_re_pos_iff (hκ : 0 < P.κ) (ha : 0 < P.ξ + P.μ)
    (hb : 0 < P.γ + P.d + P.μ) (hω : 0 < P.ω) (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ)
    (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P) :
    (∃ z ∈ spectrum ℂ ((newInfectionMatrix P - transitionMatrix P).map (algebraMap ℝ ℂ)),
      0 < z.re) ↔
      1 < Rc P := by
  rw [Rc_eq_R0 hκ ha hb hω hξ hφ hβ hα]
  exact NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 (newInfectionMatrix_nonneg hκ hβ hα)
    (transfer_isNonsingularMMatrix ha hb hω hξ hφ)

/-! ### The full linearization -/

/-- The candidate disease-free state `(0, 0, 0, S₀, V₀)` in order `(E, I, C, S, V)`.
It is an equilibrium under the hypotheses of `isSolution_const_iff`. -/
noncomputable def diseaseFreeState (P : Parameters) : Fin 3 ⊕ Fin 2 → ℝ :=
  Sum.elim ![0, 0, 0] ![S₀ P, V₀ P]

/-- Formula for the demographic block in coordinates `(S, V)` at `diseaseFreeState P`.
Its interpretation as a Jacobian block is given by `hasFDerivAt_dfe`. -/
def demographicBlock (P : Parameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(P.σ + P.μ), (1 - P.p) * P.η; P.σ, -(P.η + P.μ)]

/-- Formula for the block coupling `(E, I, C)` to `(S, V)` at `diseaseFreeState P`.
Its interpretation as a Jacobian block is given by `hasFDerivAt_dfe`. -/
noncomputable def crossBlock (P : Parameters) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, -(P.β₁ * S₀ P), -(P.α₁ * S₀ P * hillSlopeAtZero P);
    0, -(P.β₂ * V₀ P), -(P.α₂ * V₀ P * hillSlopeAtZero P)]

/-- Formula for the block lower-triangular matrix in order `(E, I, C, S, V)`, with infected
block `F - V`. For `n > 0` and `κ > 0`, `hasFDerivAt_dfe` identifies it as the derivative
at `diseaseFreeState P`. -/
noncomputable def jacobianAtDiseaseFree (P : Parameters) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (newInfectionMatrix P - transitionMatrix P) 0 (crossBlock P)
    (demographicBlock P)

/-- The right-hand sides of Eq. (2), with input and output in order `(E, I, C, S, V)`. -/
noncomputable def vectorField (P : Parameters) (x : Fin 3 ⊕ Fin 2 → ℝ) :
    Fin 3 ⊕ Fin 2 → ℝ :=
  let e := x (.inl 0)
  let i := x (.inl 1)
  let c := x (.inl 2)
  let s := x (.inr 0)
  let v := x (.inr 1)
  let newS := s * (P.β₁ * i + P.α₁ * hill P c)
  let newV := v * (P.β₂ * i + P.α₂ * hill P c)
  Sum.elim
    ![newS + newV - (P.ξ + P.μ) * e, P.ξ * e - (P.γ + P.d + P.μ) * i, P.φ * i - P.ω * c]
    ![P.Λ - (P.σ + P.μ) * s + (1 - P.p) * P.η * v - newS,
      P.σ * s - (P.η + P.μ) * v - newV]

/-- The full derivative at the disease-free state is block lower triangular in the order
`(E, I, C, S, V)`. In particular, only the block from `(S, V)` to `(E, I, C)` is forced to be
zero. -/
theorem hasFDerivAt_dfe (hn : 0 < P.n) (hκ : 0 < P.κ) :
    HasFDerivAt (vectorField P)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobianAtDiseaseFree P)))
      (diseaseFreeState P) := by
  have dE := hasFDerivAt_apply (𝕜 := ℝ) (.inl (0 : Fin 3)) (diseaseFreeState P)
  have dI := hasFDerivAt_apply (𝕜 := ℝ) (.inl (1 : Fin 3)) (diseaseFreeState P)
  have dC := hasFDerivAt_apply (𝕜 := ℝ) (.inl (2 : Fin 3)) (diseaseFreeState P)
  have dS := hasFDerivAt_apply (𝕜 := ℝ) (.inr (0 : Fin 2)) (diseaseFreeState P)
  have dV := hasFDerivAt_apply (𝕜 := ℝ) (.inr (1 : Fin 2)) (diseaseFreeState P)
  have dg := (HasDerivAt.hasFDerivAt (hasDerivAt_hill_zero hn hκ)).comp (diseaseFreeState P) dC
  have ds := dS.mul ((dI.const_mul P.β₁).add (dg.const_mul P.α₁))
  have dv := dV.mul ((dI.const_mul P.β₂).add (dg.const_mul P.α₂))
  apply hasFDerivAt_pi''
  intro j
  have hΛ := hasFDerivAt_const (𝕜 := ℝ) (c := P.Λ) (diseaseFreeState P)
  rcases j with j | j
  · fin_cases j
    · convert (ds.add dv).sub (dE.const_mul (P.ξ + P.μ)) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp [jacobianAtDiseaseFree, newInfectionMatrix, transitionMatrix,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, ContinuousLinearMap.toSpanSingleton_apply, diseaseFreeState, hill,
          hillSlopeAtZero, zero_pow hn.ne', directExposureCoefficient,
          environmentalExposureCoefficient]
        split_ifs <;> ring
    · convert (dE.const_mul P.ξ).sub (dI.const_mul (P.γ + P.d + P.μ)) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp [jacobianAtDiseaseFree, newInfectionMatrix, transitionMatrix,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three]
        ring
    · convert (dI.const_mul P.φ).sub (dC.const_mul P.ω) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp [jacobianAtDiseaseFree, newInfectionMatrix, transitionMatrix,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, sub_eq_add_neg]
  · fin_cases j
    · convert ((hΛ.sub (dS.const_mul (P.σ + P.μ))).add (dV.const_mul ((1 - P.p) * P.η))).sub ds
        using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp [jacobianAtDiseaseFree, newInfectionMatrix, transitionMatrix,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, Fin.sum_univ_two, ContinuousLinearMap.toSpanSingleton_apply,
          diseaseFreeState, hill, hillSlopeAtZero, crossBlock, demographicBlock, zero_pow hn.ne']
        split_ifs <;> ring
    · convert ((dS.const_mul P.σ).sub (dV.const_mul (P.η + P.μ))).sub dv using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp [jacobianAtDiseaseFree, newInfectionMatrix, transitionMatrix,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, Fin.sum_univ_two, ContinuousLinearMap.toSpanSingleton_apply,
          diseaseFreeState, hill, hillSlopeAtZero, crossBlock, demographicBlock, zero_pow hn.ne']
        split_ifs <;> ring

private theorem uninfected_isHurwitz (hμ : 0 < P.μ) (hσ : 0 ≤ P.σ) (hη : 0 ≤ P.η)
    (hp : 0 ≤ P.p) : (demographicBlock P).IsHurwitz := by
  unfold demographicBlock
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
  constructor
  · rw [Matrix.trace_fin_two]
    simp
    linarith
  · rw [Matrix.det_fin_two]
    simp
    have hD : 0 < demographicDenominator P := by
      exact add_pos_of_pos_of_nonneg (mul_pos hμ (by linarith))
        (mul_nonneg hσ (by nlinarith [mul_nonneg hp hη]))
    unfold demographicDenominator at hD
    nlinarith

/-- The matrix formula `jacobianAtDiseaseFree P` is Hurwitz iff `Rc P < 1`. Its demographic
block is Hurwitz under `μ > 0`, `σ, η, p ≥ 0`. The identification with the model derivative
requires `n > 0` and `κ > 0` (`hasFDerivAt_dfe`). -/
theorem jacobian_isHurwitz_iff (hμ : 0 < P.μ) (hσ : 0 ≤ P.σ) (hη : 0 ≤ P.η)
    (hp : 0 ≤ P.p) (hκ : 0 < P.κ) (hb : 0 < P.γ + P.d + P.μ) (hω : 0 < P.ω)
    (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P) :
    (jacobianAtDiseaseFree P).IsHurwitz ↔ Rc P < 1 := by
  have hD := uninfected_isHurwitz hμ hσ hη hp
  unfold jacobianAtDiseaseFree
  rw [NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff, and_iff_left hD]
  exact infected_isHurwitz_iff hκ (by positivity) hb hω hξ hφ hβ hα

/-- If `Rc P > 1`, the matrix formula `jacobianAtDiseaseFree P` has an eigenvalue with
positive real part. For `n > 0` and `κ > 0`, this is the model derivative in `hasFDerivAt_dfe`. -/
theorem jacobian_exists_re_pos (hκ : 0 < P.κ) (ha : 0 < P.ξ + P.μ) (hb : 0 < P.γ + P.d + P.μ)
    (hω : 0 < P.ω) (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P)
    (hRc : 1 < Rc P) :
    ∃ z ∈ spectrum ℂ ((jacobianAtDiseaseFree P).map (algebraMap ℝ ℂ)), 0 < z.re := by
  unfold jacobianAtDiseaseFree
  apply NextGenerationMatrix.exists_re_pos_jacobian_of_one_lt_R0 (crossBlock P) (demographicBlock P)
    (newInfectionMatrix_nonneg hκ hβ hα) (transfer_isNonsingularMMatrix ha hb hω hξ hφ)
  change 1 < NextGenerationMatrix.R0 (newInfectionMatrix P) (transitionMatrix P)
  rwa [← Rc_eq_R0 hκ ha hb hω hξ hφ hβ hα]

private theorem hasDerivAt_state {S E I V C : ℝ → ℝ}
    (h : IsSolution P S E I V C)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Sum.elim ![E s, I s, C s] ![S s, V s])
      (vectorField P (Sum.elim ![E t, I t, C t] ![S t, V t])) t := by
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with j | j
  · fin_cases j
    · exact (h.hasDerivAt_E t ht).congr_deriv (by dsimp [vectorField]; ring)
    · exact h.hasDerivAt_I t ht
    · exact h.hasDerivAt_C t ht
  · fin_cases j
    · exact (h.hasDerivAt_S t ht).congr_deriv (by dsimp [vectorField]; ring)
    · exact (h.hasDerivAt_V t ht).congr_deriv (by dsimp [vectorField]; ring)

/-- For `Rc < 1`, solutions defined for all `t ≥ 0` and starting sufficiently near the
disease-free state decay exponentially, with distance measured in the sup norm. -/
theorem globalSolution_decay (hn : 0 < P.n) (hμ : 0 < P.μ) (hσ : 0 ≤ P.σ)
    (hη : 0 ≤ P.η)
    (hp : 0 ≤ P.p) (hκ : 0 < P.κ) (hb : 0 < P.γ + P.d + P.μ) (hω : 0 < P.ω)
    (hξ : 0 ≤ P.ξ) (hφ : 0 ≤ P.φ) (hβ : 0 ≤ directExposureCoefficient P)
    (hα : 0 ≤ environmentalExposureCoefficient P)
    (hRc : Rc P < 1) :
    ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧
      ∀ {S E I V C : ℝ → ℝ},
        IsSolution P S E I V C →
        ‖Sum.elim ![E 0, I 0, C 0] ![S 0, V 0] - diseaseFreeState P‖ < δ →
        ∀ t, 0 ≤ t →
          ‖Sum.elim ![E t, I t, C t] ![S t, V t] - diseaseFreeState P‖ ≤
            K * Real.exp (-(a * t)) *
              ‖Sum.elim ![E 0, I 0, C 0] ![S 0, V 0] - diseaseFreeState P‖ := by
  have hD : 0 < demographicDenominator P := by unfold demographicDenominator; positivity
  have he : IsSolution P
      (fun _ => S₀ P) (fun _ => 0) (fun _ => 0) (fun _ => V₀ P) (fun _ => 0) :=
    (isSolution_const_iff hn hD.ne').2 ⟨rfl, rfl⟩
  have hf : vectorField P (diseaseFreeState P) = 0 :=
    (hasDerivAt_state he (t := 0) le_rfl).unique (hasDerivAt_const 0 (diseaseFreeState P))
  have ha : 0 < P.ξ + P.μ := by positivity
  rw [Rc_eq_R0 hκ ha hb hω hξ hφ hβ hα] at hRc
  obtain ⟨δ, K, a, hδ, hK, ha', hdecay⟩ :=
    NextGenerationMatrix.globalSolution_decay_of_R0_lt_one
      hf (hasFDerivAt_dfe hn hκ) (newInfectionMatrix_nonneg hκ hβ hα)
      (transfer_isNonsingularMMatrix ha hb hω hξ hφ) (uninfected_isHurwitz hμ hσ hη hp) hRc
  exact ⟨δ, K, a, hδ, hK, ha', fun h => hdecay _ fun _ ht => hasDerivAt_state h ht⟩

end Domains.Biology.Epidemiology.SVEIRFomite
