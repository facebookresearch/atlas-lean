/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.CaputoDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A Caputo fractional-order SEIPAHRF model with super-spreaders

Khalighi, Lahti, Nda\"irou, Rashkov and Torres (2025) model a population of fixed size `N` split
into susceptible `S`, exposed `E`, symptomatic infectious `I`, super-spreader `P`, asymptomatic
infectious `A`, hospitalised `H`, recovered `R` and dead `F` individuals, each evolving under a
Caputo fractional derivative of its own order in `(0, 1]`. Infection occurs at rate
`(β I + l β H + β' P + β'' A) S / N`; exposed individuals become infectious at rate `κ` and enter
`I`, `P` or `A` with probabilities `ρ₁`, `ρ₂` and `1 - ρ₁ - ρ₂`; symptomatic and super-spreading
cases are hospitalised at rate `γₐ`, recover at rate `γᵢ` and die at rates `δᵢ`, `δₚ`; asymptomatic
cases die at rate `δₐ`; hospitalised patients recover at rate `γᵣ` or die at rate `δₕ`.

## Main definitions

* `Params`, `Params.Admissible`: the parameters (rates, the fixed total population `N` and the
  eight fractional orders) and their standing assumptions.
* `Params.ϖi`, `Params.ϖp`, `Params.ϖh`: the total outflow rates of `I`, `P` and `H`,
  `ϖᵢ = γₐ + γᵢ + δᵢ`, `ϖₚ = γₐ + γᵢ + δₚ`, `ϖₕ = γᵣ + δₕ`.
* `Params.R₀`: the basic reproduction number, by its closed-form expression;
  `Params.newInfectionMatrix` and `Params.transferMatrix`, the next-generation matrices of the
  source's Theorem 4.2, whose next-generation ratio the source proves equals `Params.R₀`
  (`WantedExt.Biology.Epidemiology.SEIPAHRFSuperSpreadersWanted.R0_eq`).
* `Params.IsSolution`: the eight Caputo fractional-order equations of the model.
* `Params.InFeasibleRegion`: the feasible region `Ω` of nonnegative states whose total is at
  most `N`.
* `Params.IsEquilibrium`: a constant state at which every right-hand side vanishes;
  `Params.isEquilibrium_iff_diseaseFree` shows the equilibria are exactly the disease-free
  states `(s, 0, 0, 0, 0, 0, r, f)`, a continuum rather than a single point, correcting the
  source's naming of a single disease-free equilibrium `DFE = (N, 0, ..., 0)`.
* `Params.b₀`, `Params.b₁`, `Params.b₂`, `Params.b₃`, `Params.b₄`, `Params.V`: the coefficients
  and value of the candidate Lyapunov function `V = b₀ E + b₁ I + b₂ P + b₃ A + b₄ H`.

The further results drawn from this model (existence and uniqueness of solutions on `[0, ∞)`,
forward invariance of the feasible region when all eight fractional orders coincide, and the
Lyapunov bound and its consequences when `R₀ < 1` and the orders of `E, I, P, A, H` coincide) are
in `WantedExt.Biology.Epidemiology.SEIPAHRFSuperSpreadersWanted`. Unlike the source's Theorem 4.3,
which claims global asymptotic stability of the single state `DFE`, that module's
`stable_diseaseFree` states only stability of the whole set of disease-free equilibria: since
every `(s, 0, 0, 0, 0, 0, r, f)` is an equilibrium, `DFE` need not attract on its own. In the
integer-order case, `S` is nonincreasing
(`S' = -(β I + l β H + β' P + β'' A) S / N ≤ 0`), so from a state in `Ω` with
`E(0) > 0`, `S(t) ≤ S(0) ≤ N - E(0) < N` for every `t ≥ 0`, and the solution never returns to
`S = N`.

## References

* M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
  COVID-19 transmission incorporating asymptomatic and super-spreader individuals",
  Mathematical Biosciences 380 (2025), 109373, Section 3 (the model, system (6), with the
  initial conditions as its own equation (7)) and Section 4 (the feasible region `Ω`),
  <https://doi.org/10.1016/j.mbs.2024.109373> (preprint arXiv:2501.03428).
-/

@[expose] public section

open MetaMathlibExt

namespace Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders

/-- **SEIPAHRF super-spreader model: parameters.** The fixed total population `N`; the
transmission rates `β`, `β'` (of super-spreaders) and `β''` (of asymptomatic individuals); the
relative infectiousness `l` of hospitalised patients; the rate `κ` at which exposed individuals
become infectious; the probabilities `ρ₁`, `ρ₂` that a newly infectious individual is symptomatic
or a super-spreader; the hospitalisation rate `γₐ`; the recovery rates `γᵢ` (non-hospitalised) and
`γᵣ` (hospitalised); the death rates `δᵢ`, `δₚ`, `δₐ`, `δₕ` of `I`, `P`, `A`, `H`; and the eight
fractional orders of `S, E, I, P, A, H, R, F`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 3, system (6) and Table 1. -/
structure Params where
  /-- The fixed total population. -/
  N : ℝ
  /-- Transmission rate from symptomatic infectious individuals. -/
  β : ℝ
  /-- Transmission rate from super-spreaders. -/
  βP : ℝ
  /-- Transmission rate from asymptomatic individuals. -/
  βA : ℝ
  /-- Relative infectiousness of hospitalised patients. -/
  l : ℝ
  /-- Rate at which exposed individuals become infectious. -/
  κ : ℝ
  /-- Probability that a newly infectious individual is symptomatic. -/
  ρ₁ : ℝ
  /-- Probability that a newly infectious individual is a super-spreader. -/
  ρ₂ : ℝ
  /-- Hospitalisation rate of symptomatic and super-spreading cases. -/
  γa : ℝ
  /-- Recovery rate of non-hospitalised symptomatic and super-spreading cases. -/
  γi : ℝ
  /-- Recovery rate of hospitalised cases. -/
  γr : ℝ
  /-- Death rate of symptomatic cases. -/
  δi : ℝ
  /-- Death rate of super-spreaders. -/
  δp : ℝ
  /-- Death rate of hospitalised cases. -/
  δh : ℝ
  /-- Death rate of asymptomatic cases. -/
  δa : ℝ
  /-- Fractional order of `S`. -/
  αS : ℝ
  /-- Fractional order of `E`. -/
  αE : ℝ
  /-- Fractional order of `I`. -/
  αI : ℝ
  /-- Fractional order of `P`. -/
  αP : ℝ
  /-- Fractional order of `A`. -/
  αA : ℝ
  /-- Fractional order of `H`. -/
  αH : ℝ
  /-- Fractional order of `R`. -/
  αR : ℝ
  /-- Fractional order of `F`. -/
  αF : ℝ

namespace Params

variable (p : Params)

/-- **SEIPAHRF super-spreader model: standing assumptions.** The population and every rate are
positive, the probabilities `ρ₁, ρ₂` are nonnegative and sum to at most `1`, and every fractional
order lies in `(0, 1]`. The source restricts system (6) to orders in `(0, 1)`; the integer-order
case `α = 1` is included here as well, since `integral_E_le`
(`WantedExt.Biology.Epidemiology.SEIPAHRFSuperSpreadersWanted`) is stated for it.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 3, Table 1 and system (6). -/
structure Admissible : Prop where
  N_pos : 0 < p.N
  β_pos : 0 < p.β
  βP_pos : 0 < p.βP
  βA_pos : 0 < p.βA
  l_pos : 0 < p.l
  κ_pos : 0 < p.κ
  ρ₁_nonneg : 0 ≤ p.ρ₁
  ρ₂_nonneg : 0 ≤ p.ρ₂
  ρ_sum_le_one : p.ρ₁ + p.ρ₂ ≤ 1
  γa_pos : 0 < p.γa
  γi_pos : 0 < p.γi
  γr_pos : 0 < p.γr
  δi_pos : 0 < p.δi
  δp_pos : 0 < p.δp
  δh_pos : 0 < p.δh
  δa_pos : 0 < p.δa
  αS_mem : p.αS ∈ Set.Ioc (0 : ℝ) 1
  αE_mem : p.αE ∈ Set.Ioc (0 : ℝ) 1
  αI_mem : p.αI ∈ Set.Ioc (0 : ℝ) 1
  αP_mem : p.αP ∈ Set.Ioc (0 : ℝ) 1
  αA_mem : p.αA ∈ Set.Ioc (0 : ℝ) 1
  αH_mem : p.αH ∈ Set.Ioc (0 : ℝ) 1
  αR_mem : p.αR ∈ Set.Ioc (0 : ℝ) 1
  αF_mem : p.αF ∈ Set.Ioc (0 : ℝ) 1

/-- **Total outflow rate of the symptomatic class.** `ϖᵢ = γₐ + γᵢ + δᵢ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.1 (`ϖᵢ` after the matrix `A₂`). -/
def ϖi : ℝ := p.γa + p.γi + p.δi

/-- **Total outflow rate of the super-spreader class.** `ϖₚ = γₐ + γᵢ + δₚ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.1 (`ϖₚ` after the matrix `A₂`). -/
def ϖp : ℝ := p.γa + p.γi + p.δp

/-- **Total outflow rate of the hospitalised class.** `ϖₕ = γᵣ + δₕ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.1 (`ϖₕ` after the matrix `A₂`). -/
def ϖh : ℝ := p.γr + p.δh

/-- **Basic reproduction number.**
`R₀ = β ρ₁ (γₐ l + ϖₕ) / (ϖₕ ϖᵢ) + ρ₂ (β γₐ l + β' ϖₕ) / (ϖₕ ϖₚ) + β'' (1 - ρ₁ - ρ₂) / δₐ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, Theorem 4.2, equation (9). -/
noncomputable def R₀ : ℝ :=
  p.β * p.ρ₁ * (p.γa * p.l + p.ϖh) / (p.ϖh * p.ϖi) +
    p.ρ₂ * (p.β * p.γa * p.l + p.βP * p.ϖh) / (p.ϖh * p.ϖp) +
    p.βA * (1 - p.ρ₁ - p.ρ₂) / p.δa

/-- **SEIPAHRF super-spreader model: solutions.** `(S, E, I, P, A, H, R, F)` solves the model:
the eight functions are continuous on `ℝ`, and at every `t > 0` their Caputo derivatives of their
own orders (`Params.αS, ..., Params.αF`, `HasCaputoDerivAt`) are given by
`cD^{αS} S(t) = -(β I(t) + l β H(t) + β' P(t) + β'' A(t)) S(t) / N`,
`cD^{αE} E(t) = (β I(t) + l β H(t) + β' P(t) + β'' A(t)) S(t) / N - κ E(t)`,
`cD^{αI} I(t) = κ ρ₁ E(t) - ϖᵢ I(t)`,
`cD^{αP} P(t) = κ ρ₂ E(t) - ϖₚ P(t)`,
`cD^{αA} A(t) = κ (1 - ρ₁ - ρ₂) E(t) - δₐ A(t)`,
`cD^{αH} H(t) = γₐ (I(t) + P(t)) - ϖₕ H(t)`,
`cD^{αR} R(t) = γᵢ (I(t) + P(t)) + γᵣ H(t)` and
`cD^{αF} F(t) = δᵢ I(t) + δₚ P(t) + δₐ A(t) + δₕ H(t)`,
with `ϖᵢ`, `ϖₚ`, `ϖₕ` as in `Params.ϖi`, `Params.ϖp`, `Params.ϖh`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 3, system (6). -/
structure IsSolution (S E I P A H R F : ℝ → ℝ) : Prop where
  continuous_S : Continuous S
  continuous_E : Continuous E
  continuous_I : Continuous I
  continuous_P : Continuous P
  continuous_A : Continuous A
  continuous_H : Continuous H
  continuous_R : Continuous R
  continuous_F : Continuous F
  hasCaputoDerivAt_S : ∀ t, 0 < t → HasCaputoDerivAt p.αS S
    (-(p.β * I t + p.l * p.β * H t + p.βP * P t + p.βA * A t) * S t / p.N) t
  hasCaputoDerivAt_E : ∀ t, 0 < t → HasCaputoDerivAt p.αE E
    ((p.β * I t + p.l * p.β * H t + p.βP * P t + p.βA * A t) * S t / p.N - p.κ * E t) t
  hasCaputoDerivAt_I : ∀ t, 0 < t → HasCaputoDerivAt p.αI I
    (p.κ * p.ρ₁ * E t - p.ϖi * I t) t
  hasCaputoDerivAt_P : ∀ t, 0 < t → HasCaputoDerivAt p.αP P
    (p.κ * p.ρ₂ * E t - p.ϖp * P t) t
  hasCaputoDerivAt_A : ∀ t, 0 < t → HasCaputoDerivAt p.αA A
    (p.κ * (1 - p.ρ₁ - p.ρ₂) * E t - p.δa * A t) t
  hasCaputoDerivAt_H : ∀ t, 0 < t → HasCaputoDerivAt p.αH H
    (p.γa * (I t + P t) - p.ϖh * H t) t
  hasCaputoDerivAt_R : ∀ t, 0 < t → HasCaputoDerivAt p.αR R
    (p.γi * (I t + P t) + p.γr * H t) t
  hasCaputoDerivAt_F : ∀ t, 0 < t → HasCaputoDerivAt p.αF F
    (p.δi * I t + p.δp * P t + p.δa * A t + p.δh * H t) t

/-- **The feasible region `Ω`.** The state `(s, e, i, p', a, h, r, f)` is nonnegative in every
coordinate and its total is at most the fixed population `N`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, the feasible region `Ω` (the source's equation (7) is
the initial conditions, not `Ω` itself). -/
def InFeasibleRegion (s e i p' a h r f : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ e ∧ 0 ≤ i ∧ 0 ≤ p' ∧ 0 ≤ a ∧ 0 ≤ h ∧ 0 ≤ r ∧ 0 ≤ f ∧
    s + e + i + p' + a + h + r + f ≤ p.N

/-- **Equilibria.** `(s, e, i, p', a, h, r, f)` is an equilibrium: the right-hand sides of
`Params.IsSolution` vanish at the constant state. `r` and `f` enter no right-hand side at all (`R`
and `F` are absorbing), so they are unconstrained; `Params.isEquilibrium_iff_diseaseFree`
characterizes the equilibria.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 3, system (6), the constant solutions. -/
def IsEquilibrium (s e i p' a h _r _f : ℝ) : Prop :=
  -(p.β * i + p.l * p.β * h + p.βP * p' + p.βA * a) * s / p.N = 0 ∧
    (p.β * i + p.l * p.β * h + p.βP * p' + p.βA * a) * s / p.N - p.κ * e = 0 ∧
    p.κ * p.ρ₁ * e - p.ϖi * i = 0 ∧
    p.κ * p.ρ₂ * e - p.ϖp * p' = 0 ∧
    p.κ * (1 - p.ρ₁ - p.ρ₂) * e - p.δa * a = 0 ∧
    p.γa * (i + p') - p.ϖh * h = 0 ∧
    p.γi * (i + p') + p.γr * h = 0 ∧
    p.δi * i + p.δp * p' + p.δa * a + p.δh * h = 0

/-- **The equilibria are exactly the disease-free states.** Let the parameters `p` be admissible
(`Params.Admissible`). Then `(s, e, i, p', a, h, r, f)` is an equilibrium (`Params.IsEquilibrium`)
if and only if `e = i = p' = a = h = 0`; `s, r, f` are unconstrained, so the disease-free
equilibria form a continuum rather than a single point.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, the disease-free equilibrium `DFE = (N, 0, ..., 0)`
before Theorem 4.3; the source does not note that every `(s, 0, 0, 0, 0, 0, r, f)` is in fact an
equilibrium of system (6). -/
theorem isEquilibrium_iff_diseaseFree (hp : p.Admissible) {s e i p' a h r f : ℝ} :
    p.IsEquilibrium s e i p' a h r f ↔ e = 0 ∧ i = 0 ∧ p' = 0 ∧ a = 0 ∧ h = 0 := by
  have hi : 0 < p.ϖi := by have := hp.γa_pos; have := hp.γi_pos; have := hp.δi_pos
                           simp only [ϖi]; linarith
  have hpp : 0 < p.ϖp := by have := hp.γa_pos; have := hp.γi_pos; have := hp.δp_pos
                            simp only [ϖp]; linarith
  have hh : 0 < p.ϖh := by have := hp.γr_pos; have := hp.δh_pos
                           simp only [ϖh]; linarith
  have hk := hp.κ_pos; have hda := hp.δa_pos
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, -, -⟩
    have he : e = 0 := by
      have : p.κ * e = 0 := by linear_combination -h1 - h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hk.ne'
      · exact h
    subst he
    have hi0 : i = 0 := by
      have : p.ϖi * i = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 this).resolve_left hi.ne'
    have hp0 : p' = 0 := by
      have : p.ϖp * p' = 0 := by linear_combination -h4
      exact (mul_eq_zero.1 this).resolve_left hpp.ne'
    have ha0 : a = 0 := by
      have : p.δa * a = 0 := by linear_combination -h5
      exact (mul_eq_zero.1 this).resolve_left hda.ne'
    subst hi0 hp0 ha0
    have hh0 : h = 0 := by
      have : p.ϖh * h = 0 := by linear_combination -h6
      exact (mul_eq_zero.1 this).resolve_left hh.ne'
    exact ⟨rfl, rfl, rfl, rfl, hh0⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp [IsEquilibrium]

/-- **Next-generation infection matrix.** The matrix `F` of new-infection rates, in the compartment
order `(E, I, P, A, H)`: only the `E`-row is nonzero, since `I`, `P`, `A` and `H` are produced by
`E` leaving (`Params.IsSolution`), not by new infections. It is the Jacobian of the new-infection
terms with respect to `(E, I, P, A, H)`, evaluated at the disease-free state `S = N`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.2, equation `F`. -/
noncomputable def newInfectionMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, p.β, p.βP, p.βA, p.l * p.β;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- **Next-generation transfer matrix.** The matrix `V` of all other transfer rates among
`E, I, P, A, H`, in that compartment order.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.2, equation `V`. -/
noncomputable def transferMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.κ, 0, 0, 0, 0;
     -(p.κ * p.ρ₁), p.ϖi, 0, 0, 0;
     -(p.κ * p.ρ₂), 0, p.ϖp, 0, 0;
     -(p.κ * (1 - p.ρ₁ - p.ρ₂)), 0, 0, p.δa, 0;
     0, -p.γa, -p.γa, 0, p.ϖh]

/-- **Lyapunov coefficient of `E`.** `b₀ = δₐ ϖᵢ ϖₚ ϖₕ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def b₀ : ℝ := p.δa * p.ϖi * p.ϖp * p.ϖh

/-- **Lyapunov coefficient of `I`.** `b₁ = (β + β γₐ l / ϖₕ) δₐ ϖₕ ϖₚ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def b₁ : ℝ := (p.β + p.β * p.γa * p.l / p.ϖh) * p.δa * p.ϖh * p.ϖp

/-- **Lyapunov coefficient of `P`.** `b₂ = (β' + β γₐ l / ϖₕ) δₐ ϖᵢ ϖₕ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def b₂ : ℝ := (p.βP + p.β * p.γa * p.l / p.ϖh) * p.δa * p.ϖi * p.ϖh

/-- **Lyapunov coefficient of `A`.** `b₃ = β'' ϖᵢ ϖₕ ϖₚ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def b₃ : ℝ := p.βA * p.ϖi * p.ϖh * p.ϖp

/-- **Lyapunov coefficient of `H`.** `b₄ = β l δₐ ϖᵢ ϖₚ`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def b₄ : ℝ := p.β * p.l * p.δa * p.ϖi * p.ϖp

/-- **Candidate Lyapunov function.** `V = b₀ E + b₁ I + b₂ P + b₃ A + b₄ H`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
noncomputable def V (e i p' a h : ℝ) : ℝ :=
  p.b₀ * e + p.b₁ * i + p.b₂ * p' + p.b₃ * a + p.b₄ * h

end Params

end Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders
