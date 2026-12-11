/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.Nagumo

/-!
# The vaccinated SAIRS model

The coordinates `0, 1, 2, 3` are the susceptible, asymptomatic, symptomatic and recovered
fractions, respectively. Using all four keeps vaccination and waning immunity visible. In
particular, the interior relevant to an endemic equilibrium is relative to the unit-mass
hyperplane, not the ambient interior in four dimensions.

Source: S. Ottaviano, M. Sensi and S. Sottile, *Global stability of SAIRS epidemic models*,
Nonlinear Analysis: Real World Applications 65 (2022), 103501; arXiv:2109.05122,
equations (1)–(7), Theorem 1 and Lemmas 2 and 9.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SAIRSVaccination

/-- Transmission rates `βA, βI`, symptom onset `α`, recovery `δA, δI` and vital turnover `μ`
are positive. Waning `γ` and vaccination `ν` are nonnegative, including permanent immunity
and no vaccination. These conventions make the residence times in the SAIRS model finite. -/
structure Rates where
  βA : ℝ
  βI : ℝ
  α : ℝ
  δA : ℝ
  δI : ℝ
  μ : ℝ
  γ : ℝ
  ν : ℝ
  βA_pos : 0 < βA
  βI_pos : 0 < βI
  α_pos : 0 < α
  δA_pos : 0 < δA
  δI_pos : 0 < δI
  μ_pos : 0 < μ
  γ_nonneg : 0 ≤ γ
  ν_nonneg : 0 ≤ ν

/-- A state is `(S,A,I,R)`, in that order; the ambient space also contains nonphysical vectors. -/
abbrev State := Fin 4 → ℝ

/-- The feasible simplex: nonnegative compartment sizes with `S + A + I + R = 1`. -/
def simplex : Set State := {x | (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 + x 3 = 1}

/-- The relative interior: `S,A,I,R` are strictly positive and sum to one. -/
def positiveSimplex : Set State := {x | (∀ j, 0 < x j) ∧ x 0 + x 1 + x 2 + x 3 = 1}

/-- The four right-hand sides of equation (1) of Ottaviano–Sensi–Sottile. Infection
`(βA A + βI I) S` moves `S` to `A`; onset `α A` moves `A` to `I`. Recovery `δA A + δI I`
and vaccination `ν S` enter `R`; waning `γ R` returns to `S`. Births enter `S` at rate `μ`
and each class loses a fraction at rate `μ`. -/
noncomputable def field (p : Rates) (x : State) : State :=
  ![p.μ - (p.βA * x 1 + p.βI * x 2) * x 0 - (p.μ + p.ν) * x 0 + p.γ * x 3,
    (p.βA * x 1 + p.βI * x 2) * x 0 - (p.α + p.δA + p.μ) * x 1,
    p.α * x 1 - (p.δI + p.μ) * x 2,
    p.δA * x 1 + p.δI * x 2 + p.ν * x 0 - (p.γ + p.μ) * x 3]

/-- The basic reproduction number in Lemma 2: `(βA + βI α/(δI+μ)) (γ+μ)` divided by
`(α+δA+μ)(ν+γ+μ)`. The factor `(γ+μ)/(ν+γ+μ)` is the susceptible fraction at the DFE. -/
noncomputable def reproductionNumber (p : Rates) : ℝ :=
  (p.βA + p.βI * (p.α / (p.δI + p.μ))) * (p.γ + p.μ) /
    ((p.α + p.δA + p.μ) * (p.ν + p.γ + p.μ))

/-- The disease-free state `((γ+μ)/(ν+γ+μ), 0, 0, ν/(ν+γ+μ))` (equation (4), restoring `R`). -/
noncomputable def diseaseFree (p : Rates) : State :=
  let d := p.ν + p.γ + p.μ
  ![(p.γ + p.μ) / d, 0, 0, p.ν / d]

/-- The new-infection matrix `F` in coordinates `(A,I)` at the disease-free state. Its first row
is `(βA S₀, βI S₀)` and its second row is zero: both types of infection enter `A`
(Ottaviano–Sensi–Sottile, equation (6)). -/
noncomputable def newInfectionMatrix (p : Rates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.βA * diseaseFree p 0, p.βI * diseaseFree p 0; 0, 0]

/-- The transfer matrix `V` in coordinates `(A,I)`. Its diagonal lists the exit rates
`α+δA+μ` and `δI+μ`; `V₁₀ = -α` accounts for progression and `V₀₁ = 0`
(Ottaviano–Sensi–Sottile, equation (7)). -/
noncomputable def transferMatrix (p : Rates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.α + p.δA + p.μ, 0; -p.α, p.δI + p.μ]

/-- The algebraic endemic branch of Lemma 9. Write `q = α/(δI+μ)`, `k = α+δA+μ`,
`s = k/(βA+βI q)` and `a = (γ+μ-(ν+γ+μ)s)/(k+γ(1+q))`. The four coordinates are
`(s,a,qa,1-s-a-qa)`. It is interior precisely when the reproduction number exceeds one. -/
noncomputable def endemic (p : Rates) : State :=
  let q := p.α / (p.δI + p.μ)
  let k := p.α + p.δA + p.μ
  let s := k / (p.βA + p.βI * q)
  let a := (p.γ + p.μ - (p.ν + p.γ + p.μ) * s) / (k + p.γ * (1 + q))
  ![s, a, q * a, 1 - s - a - q * a]

-- Abbreviations used only to keep the equilibrium calculations legible.
private noncomputable abbrev qI (p : Rates) := p.α / (p.δI + p.μ)
private noncomputable abbrev kA (p : Rates) := p.α + p.δA + p.μ
private noncomputable abbrev bEff (p : Rates) := p.βA + p.βI * qI p
private noncomputable abbrev hS (p : Rates) := p.ν + p.γ + p.μ
private noncomputable abbrev kTot (p : Rates) := kA p + p.γ * (1 + qI p)
private noncomputable abbrev sStar (p : Rates) := kA p / bEff p
private noncomputable abbrev aStar (p : Rates) := (p.γ + p.μ - hS p * sStar p) / kTot p

private theorem rate_bounds (p : Rates) :
    0 < (qI p) ∧ 0 < (kA p) ∧ 0 < (bEff p) ∧ 0 < (hS p) ∧ 0 < (kTot p) := by
  have hq := div_pos p.α_pos (add_pos p.δI_pos p.μ_pos)
  have hk := add_pos (add_pos p.α_pos p.δA_pos) p.μ_pos
  exact ⟨hq, hk, add_pos p.βA_pos (mul_pos p.βI_pos hq),
    add_pos_of_nonneg_of_pos (add_nonneg p.ν_nonneg p.γ_nonneg) p.μ_pos,
    add_pos_of_pos_of_nonneg hk (mul_nonneg p.γ_nonneg (by linarith))⟩

/-- **Next-generation formula** (Ottaviano–Sensi–Sottile, Lemma 2). For positive
`βA, βI, α, δA, δI, μ` and nonnegative `γ, ν`, the spectral radius of `F V⁻¹` for the infected
coordinates `(A,I)` at the disease-free equilibrium equals the explicit reproduction number
`(βA + βI α/(δI+μ))(γ+μ)/((α+δA+μ)(ν+γ+μ))`. -/
theorem nextGeneration_R0_eq (p : Rates) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (newInfectionMatrix p)
      (transferMatrix p) = reproductionNumber p := by
  have hA : 0 < p.α + p.δA + p.μ := (rate_bounds p).2.1
  have hI := add_pos p.δI_pos p.μ_pos
  have hS₀ : 0 < p.ν + p.γ + p.μ := (rate_bounds p).2.2.2.1
  have hdet : IsUnit (transferMatrix p).det := by
    rw [transferMatrix, Matrix.det_fin_two_of, zero_mul, sub_zero]
    exact (mul_ne_zero hA.ne' hI.ne').isUnit
  let r := reproductionNumber p
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![r, p.βI * diseaseFree p 0 / (p.δI + p.μ); 0, 0]
  have hKV : K * transferMatrix p = newInfectionMatrix p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, r, newInfectionMatrix, transferMatrix, diseaseFree, reproductionNumber,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hA.ne', hI.ne', hS₀.ne']
    all_goals ring
  have hK : newInfectionMatrix p * (transferMatrix p)⁻¹ = K := by
    rw [← hKV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hspec : spectrum ℂ (K.map (algebraMap ℝ ℂ)) = {0, (r : ℂ)} := by
    ext z
    by_cases hz : z = 0 <;>
      simp [hz, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, K,
        Matrix.algebraMap_matrix_apply, Matrix.sub_apply, mul_eq_zero, sub_eq_zero]
  have hr : 0 ≤ r := div_nonneg
    (mul_nonneg (rate_bounds p).2.2.1.le (add_nonneg p.γ_nonneg p.μ_pos.le)) (mul_pos hA hS₀).le
  change (spectralRadius ℂ ((newInfectionMatrix p * (transferMatrix p)⁻¹).map
    (algebraMap ℝ ℂ))).toReal = r
  rw [hK, spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr]

/-- With permanent immunity, Lemma 2 specializes to the SAIR reproduction number from §4.1.1. -/
theorem reproductionNumber_of_no_waning (p : Rates) (h : p.γ = 0) :
    reproductionNumber p = (p.βA + p.βI * (p.α / (p.δI + p.μ))) * p.μ /
      ((p.α + p.δA + p.μ) * (p.ν + p.μ)) := by
  simp [reproductionNumber, h]

/-- At the disease-free state all four derivatives vanish, and this state is feasible. -/
theorem diseaseFree_equilibrium (p : Rates) :
    diseaseFree p ∈ simplex ∧ field p (diseaseFree p) = 0 := by
  have hd : 0 < p.ν + p.γ + p.μ := (rate_bounds p).2.2.2.1
  have hg := add_pos_of_nonneg_of_pos p.γ_nonneg p.μ_pos
  constructor
  · refine ⟨?_, ?_⟩
    · intro j
      fin_cases j <;> simp [diseaseFree, div_nonneg hg.le hd.le, div_nonneg p.ν_nonneg hd.le]
    · change (p.γ + p.μ) / (hS p) + 0 + 0 + p.ν / (hS p) = 1
      field_simp [hd.ne']
      ring
  · funext j
    fin_cases j <;> simp [field, diseaseFree] <;> field_simp [hd.ne'] <;> ring

private theorem endemic_balances (p : Rates) :
    (p.δI + p.μ) * (qI p) = p.α ∧ (bEff p) * (sStar p) = (kA p) ∧
      (kTot p) * (aStar p) = p.γ + p.μ - (hS p) * (sStar p) := by
  obtain ⟨_, _, hb, _, hd⟩ := rate_bounds p
  exact ⟨mul_div_cancel₀ _ (add_pos p.δI_pos p.μ_pos).ne', mul_div_cancel₀ _ hb.ne',
    mul_div_cancel₀ _ hd.ne'⟩

/-- The endemic branch satisfies all four stationary equations, even when it is not physical. -/
theorem endemic_equilibrium (p : Rates) : field p (endemic p) = 0 := by
  obtain ⟨hi, hs, ha⟩ := endemic_balances p
  let q := (qI p)
  let s := (sStar p)
  let a := (aStar p)
  change (p.δI + p.μ) * q = p.α at hi
  change (p.βA + p.βI * q) * s = (kA p) at hs
  change ((kA p) + p.γ * (1 + q)) * a = p.γ + p.μ - (hS p) * s at ha
  dsimp only [kA, hS] at hs ha
  funext j
  change field p ![s, a, q * a, 1 - s - a - q * a] j = 0
  fin_cases j
  · change p.μ - (p.βA * a + p.βI * (q * a)) * s - (p.μ + p.ν) * s +
        p.γ * (1 - s - a - q * a) = 0
    linear_combination -a * hs - ha
  · change (p.βA * a + p.βI * (q * a)) * s - (p.α + p.δA + p.μ) * a = 0
    linear_combination a * hs
  · change p.α * a - (p.δI + p.μ) * (q * a) = 0
    linear_combination -a * hi
  · change p.δA * a + p.δI * (q * a) + p.ν * s - (p.γ + p.μ) * (1 - s - a - q * a) = 0
    linear_combination ha + a * hi

/-- For positive `βA, βI, α, δA, δI, μ` and nonnegative `γ, ν`, the algebraic endemic branch
lies in the relative interior exactly when the reproduction number exceeds one (Lemma 9). -/
theorem endemic_mem_iff (p : Rates) :
    endemic p ∈ positiveSimplex ↔ 1 < reproductionNumber p := by
  obtain ⟨hq, hk, hb, hh, hd⟩ := rate_bounds p
  have hs := div_pos hk hb
  have hthr : 0 < (aStar p) ↔ 1 < reproductionNumber p := by
    change 0 < (p.γ + p.μ - hS p * (kA p / bEff p)) / kTot p ↔
      1 < bEff p * (p.γ + p.μ) / (kA p * hS p)
    rw [div_pos_iff_of_pos_right hd, sub_pos, ← mul_div_assoc, div_lt_iff₀ hb,
      lt_div_iff₀ (mul_pos hk hh), one_mul, mul_comm (hS p), mul_comm (p.γ + p.μ)]
  constructor
  · intro hx
    exact hthr.mp (hx.1 1)
  · intro h
    have ha := hthr.mpr h
    have hi := mul_pos hq ha
    have he := congrFun (endemic_equilibrium p) 3
    change p.δA * (aStar p) + p.δI * ((qI p) * (aStar p)) + p.ν * (sStar p) -
      (p.γ + p.μ) * (endemic p 3) = 0 at he
    have hr : 0 < endemic p 3 := by
      apply (mul_pos_iff_of_pos_left (add_pos_of_nonneg_of_pos p.γ_nonneg p.μ_pos)).mp
      linarith only [he, mul_pos p.δA_pos ha, mul_pos p.δI_pos hi, mul_nonneg p.ν_nonneg hs.le]
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> first | exact hs | exact ha | exact hi | exact hr
    · change (sStar p) + (aStar p) + (qI p) * (aStar p) +
        (1 - (sStar p) - (aStar p) - (qI p) * (aStar p)) = 1
      ring

/-- Any interior stationary state equals the explicit endemic branch (Lemma 9). -/
theorem eq_endemic_of_interior_equilibrium (p : Rates) {x : State} (hx : x ∈ positiveSimplex)
    (he : field p x = 0) : x = endemic p := by
  obtain ⟨hq, hs, ha⟩ := endemic_balances p
  obtain ⟨_, _, hb, _, hd⟩ := rate_bounds p
  have eS := congrFun he 0
  have eA := congrFun he 1
  have eI := congrFun he 2
  change p.μ - (p.βA * x 1 + p.βI * x 2) * x 0 - (p.μ + p.ν) * x 0 + p.γ * x 3 = 0 at eS
  change (p.βA * x 1 + p.βI * x 2) * x 0 - (kA p) * x 1 = 0 at eA
  change p.α * x 1 - (p.δI + p.μ) * x 2 = 0 at eI
  have hi : x 2 = (qI p) * x 1 := by
    apply mul_left_cancel₀ (add_pos p.δI_pos p.μ_pos).ne'
    linear_combination -eI - x 1 * hq
  have hS : x 0 = (sStar p) := by
    apply mul_left_cancel₀ hb.ne'
    apply mul_left_cancel₀ (hx.1 1).ne'
    dsimp only [bEff] at hs ⊢
    rw [hi] at eA
    linear_combination eA - x 1 * hs
  have hmass : x 0 + x 1 + x 2 + x 3 = 1 := hx.2
  have hR : x 3 = 1 - x 0 - x 1 - x 2 := by linarith only [hmass]
  have hA : x 1 = (aStar p) := by
    apply mul_left_cancel₀ hd.ne'
    rw [hR, hi, hS] at eS
    rw [hi, hS] at eA
    dsimp only [kTot, hS] at ha ⊢
    linear_combination -eS - eA - ha
  funext j
  fin_cases j
  · exact hS
  · exact hA
  · exact hi.trans (congrArg ((qI p) * ·) hA)
  · change x 3 = 1 - (sStar p) - (aStar p) - (qI p) * (aStar p)
    rw [hR, hi, hS, hA]

/-- **Endemic equilibrium threshold** (Ottaviano–Sensi–Sottile, Lemma 9). For positive
`βA, βI, α, δA, δI, μ` and nonnegative `γ, ν`, exactly one equilibrium with all four
compartments strictly positive and summing to one exists if and only if `R₀ > 1`. -/
theorem existsUnique_endemic_iff (p : Rates) :
    (∃! x, x ∈ positiveSimplex ∧ field p x = 0) ↔ 1 < reproductionNumber p := by
  constructor
  · rintro ⟨x, ⟨hx, he⟩, -⟩
    rwa [eq_endemic_of_interior_equilibrium p hx he, endemic_mem_iff] at hx
  · intro h
    exact ⟨endemic p, ⟨(endemic_mem_iff p).mpr h, endemic_equilibrium p⟩,
      fun _ h' => eq_endemic_of_interior_equilibrium p h'.1 h'.2⟩

/-- The total derivative of the four fractions is `μ(1-S-A-I-R)`, hence zero on the simplex. -/
theorem field_mass_balance (p : Rates) (x : State) :
    field p x 0 + field p x 1 + field p x 2 + field p x 3 =
      p.μ * (1 - (x 0 + x 1 + x 2 + x 3)) := by
  change p.μ - (p.βA * x 1 + p.βI * x 2) * x 0 - (p.μ + p.ν) * x 0 + p.γ * x 3 +
    ((p.βA * x 1 + p.βI * x 2) * x 0 - (kA p) * x 1) + (p.α * x 1 - (p.δI + p.μ) * x 2) +
    (p.δA * x 1 + p.δI * x 2 + p.ν * x 0 - (p.γ + p.μ) * x 3) = _
  dsimp only [kA]
  ring

private theorem field_boundary_nonneg (p : Rates) {x : State} (hx : ∀ j, 0 ≤ x j)
    (j : Fin 4) (hj : x j = 0) : 0 ≤ field p x j := by
  fin_cases j
  · change x 0 = 0 at hj
    simpa [field, hj] using add_nonneg p.μ_pos.le (mul_nonneg p.γ_nonneg (hx 3))
  · change x 1 = 0 at hj
    simpa [field, hj] using mul_nonneg (mul_nonneg p.βI_pos.le (hx 2)) (hx 0)
  · change x 2 = 0 at hj
    simpa [field, hj] using mul_nonneg p.α_pos.le (hx 1)
  · change x 3 = 0 at hj
    simpa [field, hj] using add_nonneg
      (add_nonneg (mul_nonneg p.δA_pos.le (hx 1)) (mul_nonneg p.δI_pos.le (hx 2)))
      (mul_nonneg p.ν_nonneg (hx 0))

private theorem field_contDiff (p : Rates) : ContDiff ℝ 1 (field p) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ 1 (fun x : State => p.μ - (p.βA * x 1 + p.βI * x 2) * x 0 -
        (p.μ + p.ν) * x 0 + p.γ * x 3)
    fun_prop
  · change ContDiff ℝ 1 (fun x : State => (p.βA * x 1 + p.βI * x 2) * x 0 - (kA p) * x 1)
    fun_prop
  · change ContDiff ℝ 1 (fun x : State => p.α * x 1 - (p.δI + p.μ) * x 2)
    fun_prop
  · change ContDiff ℝ 1 (fun x : State => p.δA * x 1 + p.δI * x 2 + p.ν * x 0 - (p.γ + p.μ) * x 3)
    fun_prop

private theorem simplex_closed : IsClosed simplex := by
  change IsClosed (Ici (0 : State) ∩ {x : State | x 0 + x 1 + x 2 + x 3 = 1})
  exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)

/-- **Positive invariance.** On any finite interval `[0,T]`, a solution of the four SAIRS
equations starting in the simplex stays there (Ottaviano–Sensi–Sottile, Theorem 1, in the
normalized four-coordinate representation). -/
theorem simplex_invariant (p : Rates) {x : ℝ → State} {T : ℝ}
    (h : IsIntegralCurveOn x (fun _ => field p) (Icc 0 T)) (h₀ : x 0 ∈ simplex) :
    MapsTo x (Icc 0 T) simplex := by
  refine Nagumo.mapsTo_of_mem_posTangentConeAt (field_contDiff p).locallyLipschitz simplex_closed
    ?_ h h₀
  · intro y hy
    apply Nagumo.mem_posTangentConeAt_iff.mpr
    intro ε hε δ hδ
    have hcoord (j : Fin 4) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ y j + t * field p y j := by
      rcases (hy.1 j).eq_or_lt with hz | hp
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        rw [← hz, zero_add]
        exact mul_nonneg (le_of_lt ht) (field_boundary_nonneg p hy.1 j hz.symm)
      · have hc : Continuous (fun t : ℝ => y j + t * field p y j) := by fun_prop
        have hn : ∀ᶠ t : ℝ in 𝓝 0, 0 < y j + t * field p y j :=
          (hc.tendsto 0) (Ioi_mem_nhds (by simpa using hp))
        exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htδ, hnn⟩ := (hpos.and (hsmall.and (Filter.eventually_all.mpr hcoord))).exists
    refine ⟨t, ht, htδ, y + t • field p y, ⟨hnn, ?_⟩, ?_⟩
    · change y 0 + t * field p y 0 + (y 1 + t * field p y 1) + (y 2 + t * field p y 2) +
        (y 3 + t * field p y 3) = 1
      have hm := field_mass_balance p y
      rw [hy.2, sub_self, mul_zero] at hm
      linear_combination hy.2 + t * hm
    · simp [mul_nonneg hε.le (le_of_lt ht)]

/-- **Forward existence on the simplex.** From every feasible initial state a solution exists
for all `t ≥ 0`. This follows from Theorem 1 and compact continuation of the polynomial field. -/
theorem exists_forwardSolution (p : Rates) (y : State) (hy : y ∈ simplex) :
    ∃ x : ℝ → State, x 0 = y ∧ IsIntegralCurveOn x (fun _ => field p) (Ici 0) := by
  have hK : IsCompact simplex := by
    refine (isCompact_Icc (a := (0 : State)) (b := 1)).of_isClosed_subset simplex_closed ?_
    intro z hz
    refine ⟨hz.1, fun j => ?_⟩
    change z j ≤ 1
    have hsum : z 0 + z 1 + z 2 + z 3 = 1 := hz.2
    fin_cases j <;> first | change z 0 ≤ 1 | change z 1 ≤ 1 | change z 2 ≤ 1 | change z 3 ≤ 1
    all_goals linarith only [hsum, hz.1 0, hz.1 1, hz.1 2, hz.1 3]
  obtain ⟨J, x, hx, _, h₀, hseg, hode, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun z : ℝ × State => field p z.2) 0 y isOpen_univ trivial
      ((field_contDiff p).continuous.comp continuous_snd).continuousOn (fun z _ => by
        obtain ⟨K, s, hs, hK⟩ := (field_contDiff p).locallyLipschitz z.2
        exact ⟨K, univ ×ˢ s, prod_mem_nhds univ_mem hs,
          fun _ a b ha hb => hK.dist_le_mul a ha.1.2 b hb.1.2⟩)
  have hstay (t : ℝ) (ht : t ∈ J) (ht₀ : 0 ≤ t) : x t ∈ simplex :=
    simplex_invariant p (fun s hs => (hode s (hseg 0 h₀ t ht hs)).2.hasDerivWithinAt)
      (hx ▸ hy) (right_mem_Icc.mpr ht₀)
  have hglobal : Ici 0 ⊆ J := by
    intro b hb
    by_contra hnot
    obtain ⟨⟨a, ha, hleave⟩, _⟩ :=
      hexit (Icc 0 b ×ˢ simplex) (isCompact_Icc.prod hK) (subset_univ _)
    have hm : max a 0 ∈ J := by rcases max_cases a 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
    have hmb : max a 0 ≤ b := le_of_not_gt fun h => hnot (hseg 0 h₀ _ hm ⟨hb, h.le⟩)
    exact hleave _ hm (le_max_left ..) ⟨⟨le_max_right .., hmb⟩, hstay _ hm (le_max_right ..)⟩
  exact ⟨x, hx, fun t ht => (hode t (hglobal ht)).2.hasDerivWithinAt⟩

/-- Lyapunov stability of `z` relative to initial states in `D`: given `ε > 0`, some `δ > 0`
keeps every forward solution starting in `D` within `δ` of `z` inside the `ε`-ball for all
nonnegative time. -/
def StableOn (p : Rates) (z : State) (D : Set State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => field p) (Ici 0) →
    x 0 ∈ D → dist (x 0) z < δ → ∀ t ≥ 0, dist (x t) z < ε

/-- `z` attracts `D` if every forward solution of the SAIRS equations starting in `D` converges
to `z` in the state-space topology as `t` tends to infinity. -/
def AttractsOn (p : Rates) (z : State) (D : Set State) : Prop :=
  ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => field p) (Ici 0) → x 0 ∈ D → Tendsto x atTop (𝓝 z)

end SAIRSVaccination
