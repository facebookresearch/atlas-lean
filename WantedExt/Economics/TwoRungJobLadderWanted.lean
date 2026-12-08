/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace MathlibExt.Economics.TwoRungJobLadderWanted

/-- On-the-job search intensity `λ₀ + Ω * λ₁` as a function of the search
    choice `Ω ∈ {0, 1}`: passive search at intensity `λ₀`, active search at
    intensity `λ₀ + λ₁`. -/
def searchIntensity (lam0 lam1 Om : ℝ) : ℝ := lam0 + Om * lam1

/-- Effective measure of searchers `s(Ω) = u + λ(Ω) * γ`: the unemployed plus
    the low-productivity employed weighted by their search intensity. -/
def effSearchers (u gamma lam0 lam1 Om : ℝ) : ℝ :=
  u + searchIntensity lam0 lam1 Om * gamma

/-- Per-searcher job-finding rate `m(θ)`, i.e. `m(θ, 1)` by constant returns:
    an unemployed worker finds a job at this rate. -/
def jobFindingRate (m : ℝ → ℝ → ℝ) (theta : ℝ) : ℝ := m theta 1

/-- Vacancy-filling rate `q(θ) = m(θ) / θ`. -/
noncomputable def vacancyFillRate (m : ℝ → ℝ → ℝ) (theta : ℝ) : ℝ :=
  m theta 1 / theta

/-- **Two-rung job ladder with a choice of on-the-job search intensity.**
The model predicate holds of the parameters, the matching function and the time
paths exactly when all of the following hold. Time is continuous. A unit measure of
risk-neutral workers discounting at rate `r > 0` are unemployed (measure `u`), employed
in a low-productivity job (`gamma`) or employed in a high-productivity job (`xi`), with
the stocks summing to one. Output in a job is `p * y` with aggregate productivity `p`
and match productivity `yLow` for jobs found from unemployment, `yHigh > yLow` for jobs
found from a low-productivity job. The unemployed get flow utility `p * b`. Workers in
low-productivity jobs search passively at no cost with intensity `lam0 > 0`, or actively
at intensity `lam0 + lam1` (`lam1 > 0`) at flow cost `p * k`; workers in
high-productivity jobs do not search. The individual search choice is `omega ∈ {0, 1}`,
the aggregate one `Omega ∈ {0, 1}`.

Firms open vacancies at flow cost `c`. A constant-returns matching function `m`,
strictly increasing in each argument when the other argument is positive, and concave
in each argument, meets vacancies `vv` with the effective measure of searchers; with
tightness `theta = vv / s` an unemployed worker finds a job at rate `m theta`, a
low-productivity worker at rate `lambda * m theta`, and a vacancy is filled at rate
`q theta = m theta / theta`. Jobs end at rate `delta > 0`. Search intensity is private
information, so the individual choice `omega` enters only the low-employed worker's
Bellman equation while firms and wages respond to the aggregate choice `Omega`.

The values of unemployment, low- and high-productivity employment, vacancies and filled
jobs satisfy the Bellman equations; wages are the sequential-auction wages with offer
matching; the stocks evolve by the laws of motion. The statement supplies standard
source-backed conditions the terse page omits: positive aggregate productivity,
nonnegative stocks, a positive effective measure of searchers and market tightness, and
differentiability of the value and stock paths.

Source: J. Eeckhout and I. Lindenlaub, "Unemployment cycles", American Economic
Journal: Macroeconomics 11(4):175–234, 2019,
https://doi.org/10.1257/mac.20180105: Section I (agents and technology, market
frictions and search, the Bellman equations (1)–(6), wage setting (7)–(8) and the laws
of motion (9)–(11)). -/
def_wanted IsTwoRungJobLadder
    (r p b yLow yHigh lam0 lam1 k c delta : ℝ)
    (m : ℝ → ℝ → ℝ)
    (u gamma xi vv theta : ℝ → ℝ)
    (omega Omega : ℝ → ℝ)
    (U Elow Ehigh V Jlow Jhigh wLow wHigh : ℝ → ℝ) :
    {P : Prop // P ↔
      -- Parameter restrictions.
      (0 < r)
      ∧ (0 < p)
      ∧ (0 < lam0)
      ∧ (0 < lam1)
      ∧ (0 < delta)
      ∧ (yLow < yHigh)
      -- Matching function: constant returns, strict monotonicity in each
      -- argument when the other is positive, concavity in each argument.
      ∧ (∀ (a v s : ℝ), 0 ≤ a → 0 ≤ v → 0 ≤ s →
        m (a * v) (a * s) = a * m v s)
      ∧ (∀ (v₁ v₂ s : ℝ), 0 ≤ v₁ → v₁ < v₂ → 0 < s →
        m v₁ s < m v₂ s)
      ∧ (∀ (v s₁ s₂ : ℝ), 0 < v → 0 ≤ s₁ → s₁ < s₂ →
        m v s₁ < m v s₂)
      ∧ (∀ (v₁ v₂ s a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        0 ≤ v₁ → 0 ≤ v₂ → 0 ≤ s →
        a * m v₁ s + b * m v₂ s ≤ m (a * v₁ + b * v₂) s)
      ∧ (∀ (v s₁ s₂ a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        0 ≤ v → 0 ≤ s₁ → 0 ≤ s₂ →
        a * m v s₁ + b * m v s₂ ≤ m v (a * s₁ + b * s₂))
      -- Individual and aggregate search choices are binary.
      ∧ (∀ (t : ℝ), omega t = 0 ∨ omega t = 1)
      ∧ (∀ (t : ℝ), Omega t = 0 ∨ Omega t = 1)
      -- Stocks are nonnegative, effective searchers and tightness are positive,
      -- and tightness satisfies `θ * s = v`.
      ∧ (∀ (t : ℝ), 0 ≤ u t)
      ∧ (∀ (t : ℝ), 0 ≤ gamma t)
      ∧ (∀ (t : ℝ), 0 ≤ xi t)
      ∧ (∀ (t : ℝ), 0 < effSearchers (u t) (gamma t) lam0 lam1 (Omega t))
      ∧ (∀ (t : ℝ), 0 < theta t)
      ∧ (∀ (t : ℝ),
        theta t * effSearchers (u t) (gamma t) lam0 lam1 (Omega t) = vv t)
      -- Value and stock paths are differentiable.
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ U t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ Elow t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ Ehigh t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ V t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ Jlow t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ Jhigh t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ gamma t)
      ∧ (∀ (t : ℝ), DifferentiableAt ℝ xi t)
      -- Stocks sum to one.
      ∧ (∀ (t : ℝ), u t + gamma t + xi t = 1)
      -- Bellman equation for unemployment.
      ∧ (∀ (t : ℝ), r * U t
        = p * b + jobFindingRate m (theta t) * (Elow t - U t) + deriv U t)
      -- Bellman equation for high-productivity employment.
      ∧ (∀ (t : ℝ), r * Ehigh t
        = wHigh t - delta * (Ehigh t - U t) + deriv Ehigh t)
      -- Bellman equation for low-productivity employment.
      ∧ (∀ (t : ℝ), r * Elow t
        = wLow t - omega t * p * k
          + searchIntensity lam0 lam1 (omega t) * jobFindingRate m (theta t)
            * (Ehigh t - Elow t)
          - delta * (Elow t - U t) + deriv Elow t)
      -- Bellman equation for vacancies.
      ∧ (∀ (t : ℝ), r * V t
        = -c + vacancyFillRate m (theta t)
            * (u t / effSearchers (u t) (gamma t) lam0 lam1 (Omega t) * Jlow t
              + searchIntensity lam0 lam1 (Omega t) * gamma t
                / effSearchers (u t) (gamma t) lam0 lam1 (Omega t) * Jhigh t
              - V t)
          + deriv V t)
      -- Bellman equation for filled low-productivity jobs.
      ∧ (∀ (t : ℝ), r * Jlow t
        = p * yLow - wLow t
          - (searchIntensity lam0 lam1 (Omega t)
              * jobFindingRate m (theta t) + delta)
            * (Jlow t - V t)
          + deriv Jlow t)
      -- Bellman equation for filled high-productivity jobs.
      ∧ (∀ (t : ℝ), r * Jhigh t
        = p * yHigh - wHigh t - delta * (Jhigh t - V t) + deriv Jhigh t)
      -- Sequential-auction wage in low-productivity jobs.
      ∧ (∀ (t : ℝ), wLow t
        = p * (b * (r + searchIntensity lam0 lam1 (Omega t)
                  * jobFindingRate m (theta t) + delta) / (r + delta)
            - searchIntensity lam0 lam1 (Omega t)
              * jobFindingRate m (theta t) / (r + delta) * yLow
            + Omega t * k))
      -- Sequential-auction wage in high-productivity jobs.
      ∧ (∀ (t : ℝ), wHigh t = p * yLow)
      -- Law of motion for low-productivity employment.
      ∧ (∀ (t : ℝ), deriv gamma t
        = u t * jobFindingRate m (theta t)
          - gamma t * (delta + searchIntensity lam0 lam1 (Omega t)
            * jobFindingRate m (theta t)))
      -- Law of motion for high-productivity employment.
      ∧ (∀ (t : ℝ), deriv xi t
        = gamma t * searchIntensity lam0 lam1 (Omega t)
          * jobFindingRate m (theta t) - delta * xi t)}

end MathlibExt.Economics.TwoRungJobLadderWanted
