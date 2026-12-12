/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bank runs and costly state verification

The Diamond–Dybvig bank-run theorem and the Townsend / Gale–Hellwig debt optimality theorem.
-/

@[expose] public section

namespace WantedExt.Economics.FinancialIntermediationContractsWanted

open MeasureTheory

/-- Diamond–Dybvig economy: return `R > 1`, discount `ρ ∈ (R⁻¹, 1]`, and a twice
differentiable, strictly increasing, strictly concave `u` on `(0, ∞)` with Inada conditions and
relative risk aversion `-c u''(c) / u'(c) > 1`.
Source: Diamond–Dybvig (1983), https://doi.org/10.1086/261155. -/
structure DDEconomy where
  u : ℝ → ℝ
  R : ℝ
  rho : ℝ
  one_lt_R : 1 < R
  inv_R_lt_rho : R⁻¹ < rho
  rho_le_one : rho ≤ 1
  hasDeriv : ∀ c, 0 < c → HasDerivAt u (deriv u c) c
  hasDeriv2 : ∀ c, 0 < c → HasDerivAt (deriv u) (deriv (deriv u) c) c
  cont2 : ContinuousOn (deriv (deriv u)) (Set.Ioi 0)
  strictMono : StrictMonoOn u (Set.Ioi 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ioi 0) u
  inada_zero : Filter.Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  inada_top : Filter.Tendsto (deriv u) Filter.atTop (nhds 0)
  rra : ∀ c, 0 < c → deriv u c < -(c * deriv (deriv u) c)

/-- `(c₁, c₂)` solves `u'(c₁) = ρ R u'(c₂)` and `t c₁ + (1 - t) c₂ / R = 1`.
Source: https://doi.org/10.1086/261155. -/
def IsOptimalPair (E : DDEconomy) (t c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ deriv E.u c1 = E.rho * E.R * deriv E.u c2 ∧
    t * c1 + (1 - t) * c2 / E.R = 1

/-- Allocation `cTi`: consumption of type `i` at date `T`. -/
structure DDAllocation where
  c11 : ℝ
  c21 : ℝ
  c12 : ℝ
  c22 : ℝ

/-- Feasibility: nonnegative, `c11 > 0`, `c12 + c22 > 0`, and
`t c11 + (1 - t) c12 + (t c21 + (1 - t) c22) / R ≤ 1`.
Source: https://doi.org/10.1086/261155. -/
def IsFeasible (E : DDEconomy) (t : ℝ) (a : DDAllocation) : Prop :=
  0 < a.c11 ∧ 0 ≤ a.c21 ∧ 0 ≤ a.c12 ∧ 0 ≤ a.c22 ∧ 0 < a.c12 + a.c22 ∧
    t * a.c11 + (1 - t) * a.c12 + (t * a.c21 + (1 - t) * a.c22) / E.R ≤ 1

/-- Ex ante welfare `t u(c11) + (1 - t) ρ u(c12 + c22)`. -/
noncomputable def welfare (E : DDEconomy) (t : ℝ) (a : DDAllocation) : ℝ :=
  t * E.u a.c11 + (1 - t) * E.rho * E.u (a.c12 + a.c22)

/-- **Diamond–Dybvig optimal risk sharing.** A solution `(c₁, c₂)` of the first-order condition
and budget exists; a feasible allocation is optimal iff type 1 consumes only at `T = 1`, type 2
only at `T = 2`, and `(c11, c22)` is such a solution; then `1 < c₁ < c₂ < R`, type 2 does not
envy type 1, and welfare strictly beats autarky.
Source: Diamond–Dybvig (1983), https://doi.org/10.1086/261155. -/
theorem_wanted diamondDybvig_optimal_risk_sharing (E : DDEconomy) (t : ℝ)
    (ht : t ∈ Set.Ioo 0 1) :
    (∃ c1 c2, IsOptimalPair E t c1 c2) ∧
    (∀ a, IsFeasible E t a →
      ((∀ b, IsFeasible E t b → welfare E t b ≤ welfare E t a) ↔
        a.c21 = 0 ∧ a.c12 = 0 ∧ IsOptimalPair E t a.c11 a.c22)) ∧
    ∀ c1 c2, IsOptimalPair E t c1 c2 → 1 < c1 ∧ c1 < c2 ∧ c2 < E.R ∧ E.u c1 ≤ E.u c2 ∧
      t * E.u 1 + (1 - t) * E.rho * E.u E.R < t * E.u c1 + (1 - t) * E.rho * E.u c2

/-- Utility in `EReal`, with zero consumption worth `⊥`. -/
noncomputable def utilE (E : DDEconomy) (c : ℝ) : EReal :=
  if 0 < c then (E.u c : EReal) else ⊥

/-- Probability of being served at `T = 1` when the fraction `f` withdraws: `min 1 (1/(r₁ f))`.
-/
noncomputable def servedProb (r1 f : ℝ) : ℝ :=
  if r1 * f ≤ 1 then 1 else 1 / (r1 * f)

/-- `V₂(f, r₁) = max (R (1 - r₁ f) / (1 - f)) 0` for `f < 1` and `V₂(1, r₁) = 0`.
Source: https://doi.org/10.1086/261155. -/
noncomputable def depositV2 (E : DDEconomy) (r1 f : ℝ) : ℝ :=
  if f < 1 then max (E.R * (1 - r1 * f) / (1 - f)) 0 else 0

/-- Expected utility of withdrawing: payment `r₁` with probability `p`, nothing otherwise. -/
noncomputable def withdrawEU (E : DDEconomy) (r1 p : ℝ) : EReal :=
  (p : EReal) * utilE E r1 + ((1 - p : ℝ) : EReal) * ⊥

/-- Nash equilibrium of the withdrawal game in which fractions `a₁`, `a₂` of types 1, 2 withdraw,
`f = t a₁ + (1 - t) a₂`, `prob f` is the probability of service and `v2 f` the date-2 payment.
Source: https://doi.org/10.1086/261155. -/
def IsWithdrawalNE (E : DDEconomy) (t r1 : ℝ) (prob v2 : ℝ → ℝ) (a1 a2 : ℝ) : Prop :=
  (a1 < 1 → withdrawEU E r1 (prob (t * a1 + (1 - t) * a2)) ≤ ⊥) ∧
  (0 < a2 → (E.rho : EReal) * utilE E (v2 (t * a1 + (1 - t) * a2)) ≤
    (E.rho : EReal) * withdrawEU E r1 (prob (t * a1 + (1 - t) * a2))) ∧
  (a2 < 1 → (E.rho : EReal) * withdrawEU E r1 (prob (t * a1 + (1 - t) * a2)) ≤
    (E.rho : EReal) * utilE E (v2 (t * a1 + (1 - t) * a2)))

/-- Payment probability under suspension of convertibility at `f̂`. -/
noncomputable def suspProb (fhat f : ℝ) : ℝ := if f ≤ fhat then 1 else fhat / f

/-- Date-2 payment under suspension at `f̂`: `R (1 - r₁ m) / (1 - m)`, `m = min f f̂`. -/
noncomputable def suspV2 (E : DDEconomy) (r1 fhat f : ℝ) : ℝ :=
  E.R * (1 - r1 * min f fhat) / (1 - min f fhat)

/-- Date-2 payment to a waiting depositor under deposit insurance paying `v1 f` at date 1: the
reinvested remainder `(1 - f v1 f) R / (1 - f)` for `f < 1`, and for a unilateral waiter at
`f = 1` the left limit of the same tax-mechanism payment.
Source: https://doi.org/10.1086/261155. -/
noncomputable def insuredWait (E : DDEconomy) (v1 : ℝ → ℝ) (f : ℝ) : ℝ :=
  if f < 1 then E.R * (1 - f * v1 f) / (1 - f) else
    Filter.limUnder (nhdsWithin 1 (Set.Iio 1)) (fun g => E.R * (1 - g * v1 g) / (1 - g))

/-- Nash equilibrium of the insured withdrawal game: every withdrawer receives `v1 f`, every
waiter `insuredWait E v1 f`, with `f = t a₁ + (1 - t) a₂`.
Source: https://doi.org/10.1086/261155. -/
def IsInsuredNE (E : DDEconomy) (t : ℝ) (v1 : ℝ → ℝ) (a1 a2 : ℝ) : Prop :=
  (a1 < 1 → utilE E (v1 (t * a1 + (1 - t) * a2)) ≤ ⊥) ∧
  (0 < a2 → utilE E (insuredWait E v1 (t * a1 + (1 - t) * a2)) ≤
    utilE E (v1 (t * a1 + (1 - t) * a2))) ∧
  (a2 < 1 → utilE E (v1 (t * a1 + (1 - t) * a2)) ≤
    utilE E (insuredWait E v1 (t * a1 + (1 - t) * a2)))

/-- **Diamond–Dybvig bank runs, suspension and deposit insurance.** With `r₁ = c₁*`:
the truthful profile is an equilibrium attaining the optimum, the run profile is an equilibrium
with ex ante utility below autarky, and suspension at `f̂ = t` makes waiting dominant for type 2
with the truthful profile the unique equilibrium. With `t` random and nondegenerate on `(0, 1)`,
no sequential-service payment schedule attains `(c¹*(t), c²*(t))`, while deposit insurance with a
post-realization tax `τ(f)` that respects date-1 resources (`f v₁(f) ≤ 1` for `f ∈ [0, 1]`)
makes withdrawal by type strictly dominant at every `f ∈ [0, 1]`, the truthful profile the
unique equilibrium, and attains the optimum.
Source: Diamond–Dybvig (1983), https://doi.org/10.1086/261155. -/
theorem_wanted diamondDybvig_bank_run (E : DDEconomy) :
    (∀ t c1 c2, t ∈ Set.Ioo 0 1 → IsOptimalPair E t c1 c2 →
      IsWithdrawalNE E t c1 (servedProb c1) (depositV2 E c1) 1 0 ∧ depositV2 E c1 t = c2 ∧
      IsWithdrawalNE E t c1 (servedProb c1) (depositV2 E c1) 1 1 ∧
      (t : EReal) * withdrawEU E c1 (servedProb c1 1) +
          ((1 - t : ℝ) : EReal) * ((E.rho : EReal) * withdrawEU E c1 (servedProb c1 1)) <
        ((t * E.u 1 + (1 - t) * E.rho * E.u E.R : ℝ) : EReal) ∧
      (∀ f ∈ Set.Icc (0 : ℝ) 1, c1 ≤ suspV2 E c1 t f) ∧ suspV2 E c1 t t = c2 ∧
      ∀ a1 ∈ Set.Icc (0 : ℝ) 1, ∀ a2 ∈ Set.Icc (0 : ℝ) 1,
        IsWithdrawalNE E t c1 (suspProb t) (suspV2 E c1 t) a1 a2 ↔ a1 = 1 ∧ a2 = 0) ∧
    ∀ (μ : Measure ℝ) (c1s c2s : ℝ → ℝ), IsProbabilityMeasure μ → μ (Set.Ioo 0 1) = 1 →
      (∀ x, μ {x} < 1) → (∀ t ∈ Set.Ioo (0 : ℝ) 1, IsOptimalPair E t (c1s t) (c2s t)) →
      (∀ pay1 pay2 : ℝ → ℝ, ¬ ∀ᵐ t ∂μ,
        (∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ico 0 t)), pay1 x = c1s t) ∧
          pay2 t = c2s t) ∧
      ∃ (r1 : ℝ) (τ : ℝ → ℝ),
        (∀ f ∈ Set.Icc (0 : ℝ) 1, f * (r1 * (1 - τ f)) ≤ 1) ∧
        (∃ L, Filter.Tendsto (fun g => E.R * (1 - g * (r1 * (1 - τ g))) / (1 - g))
          (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
          insuredWait E (fun g => r1 * (1 - τ g)) 1 = L) ∧
        (∀ f ∈ Set.Icc (0 : ℝ) 1, 0 < r1 * (1 - τ f) ∧
          r1 * (1 - τ f) < insuredWait E (fun g => r1 * (1 - τ g)) f) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, r1 * (1 - τ t) = c1s t ∧
          insuredWait E (fun g => r1 * (1 - τ g)) t = c2s t ∧
          ∀ a1 ∈ Set.Icc (0 : ℝ) 1, ∀ a2 ∈ Set.Icc (0 : ℝ) 1,
            IsInsuredNE E t (fun g => r1 * (1 - τ g)) a1 a2 ↔ a1 = 1 ∧ a2 = 0

/-- Costly state verification model: returns on `X = [x₀, x₁]` with law `ν = g · Lebesgue`,
`g` measurable and positive on `X`, verification cost `c > 0`, required return `K`, borrower
utility `u` increasing and concave.
Source: Townsend (1979), https://doi.org/10.1016/0022-0531(79)90031-0. -/
structure CSVModel where
  xlo : ℝ
  xhi : ℝ
  c : ℝ
  K : ℝ
  lo_lt_hi : xlo < xhi
  c_pos : 0 < c
  g : ℝ → ENNReal
  g_meas : Measurable g
  g_pos : ∀ x ∈ Set.Icc xlo xhi, 0 < g x
  g_zero : ∀ x ∉ Set.Icc xlo xhi, g x = 0
  isProb : IsProbabilityMeasure ((volume : Measure ℝ).withDensity g)
  u : ℝ → ℝ
  u_mono : StrictMono u
  u_concave : ConcaveOn ℝ Set.univ u

/-- Incentive compatibility of `(S, R)`: in no state `x` can the borrower gain by announcing an
unverified `x̂ ∉ S` whose payment `R x̂ ≤ x` is affordable.
Source: https://doi.org/10.2307/2297737. -/
def IsIC (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc M.xlo M.xhi, ∀ y ∈ Set.Icc M.xlo M.xhi \ S, Rp y ≤ x → Rp x ≤ Rp y

/-- Admissible contract: measurable `S ⊆ X`, measurable integrable `R`, limited liability
`R x ≤ x`, incentive compatible, and `E[R(x) - c 1_S(x)] ≥ K`. -/
def IsAdmissible (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  MeasurableSet S ∧ S ⊆ Set.Icc M.xlo M.xhi ∧ Measurable Rp ∧
    Integrable Rp ((volume : Measure ℝ).withDensity M.g) ∧
    (∀ x ∈ Set.Icc M.xlo M.xhi, Rp x ≤ x) ∧ IsIC M S Rp ∧
    M.K ≤ ∫ x, (Rp x - S.indicator (fun _ => M.c) x) ∂((volume : Measure ℝ).withDensity M.g)

/-- Optimal contract: admissible and maximizing `E[u(x - R(x))]` among admissible contracts. -/
def IsOptimalContract (M : CSVModel) (S : Set ℝ) (Rp : ℝ → ℝ) : Prop :=
  IsAdmissible M S Rp ∧ ∀ S' Rp', IsAdmissible M S' Rp' →
    ∫ x, M.u (x - Rp' x) ∂((volume : Measure ℝ).withDensity M.g) ≤
      ∫ x, M.u (x - Rp x) ∂((volume : Measure ℝ).withDensity M.g)

/-- **Townsend / Gale–Hellwig.** This declaration states exactly two results. (1) Townsend's
incentive-compatibility characterization for a general increasing concave `u`: with `S ≠ X` and
limited liability, `(S, R)` is incentive compatible iff `R = D` off `S` and `R x ≤ D` on `S`
where `x ≥ D`. (2) The Gale–Hellwig standard debt theorem under risk neutrality (`u` positive
affine): if an admissible contract exists, an optimal contract is the standard debt contract with
face value `D`, verification on `S = {x < D}`, `R x = x` on `S` and `R x = D` off `S`; this
also realizes Townsend's lower-interval form in the risk-neutral case.
Sources: https://doi.org/10.1016/0022-0531(79)90031-0, https://doi.org/10.2307/2297737. -/
theorem_wanted townsend_galeHellwig_debt (M : CSVModel) :
    (∀ (S : Set ℝ) (Rp : ℝ → ℝ), S ⊆ Set.Icc M.xlo M.xhi →
      (∃ x ∈ Set.Icc M.xlo M.xhi, x ∉ S) → (∀ x ∈ Set.Icc M.xlo M.xhi, Rp x ≤ x) →
      (IsIC M S Rp ↔ ∃ D : ℝ, (∀ x ∈ Set.Icc M.xlo M.xhi \ S, Rp x = D) ∧
        ∀ x ∈ S, D ≤ x → Rp x ≤ D)) ∧
    ((∃ S Rp, IsAdmissible M S Rp) → (∃ a b : ℝ, 0 < a ∧ ∀ y, M.u y = a * y + b) →
      ∃ D : ℝ, IsOptimalContract M (Set.Icc M.xlo M.xhi ∩ Set.Iio D)
        (fun x => if x < D then x else D))

end WantedExt.Economics.FinancialIntermediationContractsWanted
