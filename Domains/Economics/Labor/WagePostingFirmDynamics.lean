/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Labor market with firm dynamics and privately known productivity

The environment of Coles and Mortensen's continuous-time labor market with wage posting: a unit
measure of identical workers, and firms of productivity `x ∈ [0, 1]`. `LaborMarket` collects the
primitives and their assumptions. `LaborMarket.revenue` and `LaborMarket.hiringCost` are a
firm's flow revenue and hiring cost, `startupProductivity` is the uniform productivity of new
firms, `LaborMarket.entrepreneurSuccessRate` is the rate at which each entrepreneur starts a firm,
`AcceptsOutsideOffer` is the worker's choice between the current job and an outside offer, and
`WorkerDistribution.employmentCDF` is the distribution `G(x)` of workers that, with the aggregate
productivity `θ`, forms the aggregate state.

## Implementation notes

* Aggregate productivity lives in the subtype `[θlo, θhi]`, and firm productivity in the unit
  interval `I`. The transition probabilities `H(θ' | θ)` and the productivity shocks `Γ₁(· | x)`
  are Markov kernels; `Γ₁(z | x)` is the kernel's mass of `[0, z]`.
* "Increasing" in each argument of `p` is weak monotonicity, as the source writes it.
* The source's conventions that firms post wages without committing to future wages and without
  matching outside offers, that job offers are allocated at random across all workers, and that a
  rejected job cannot be recalled describe the strategic setting of the equilibrium notion; they
  are not separate definitions here. Nor are the private knowledge of `x` (known only to the
  firm), the workers being risk neutral and infinitely lived, and new firms starting with one
  employee.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory unitInterval

namespace Domains.Economics.WagePostingFirmDynamics

/-- **Labor market with firm dynamics and privately known productivity.** The primitives of the
labor market, with a unit measure of identical workers:

* the workers' discount rate `r > 0` and the flow `b ≥ 0` of home production of the unemployed;
* aggregate productivity `θ ∈ [θlo, θhi]`, which changes at Poisson rate `α ≥ 0` according to
  the Markov kernel `H` of transition probabilities `H(θ' | θ)`;
* output per employee `p(x, θ)` of a firm of productivity `x ∈ [0, 1]`, increasing in both
  arguments, with `p(0, θ) > b`;
* the hiring cost function `c`, continuously differentiable and strictly convex on `[0, ∞)`,
  with `c(0) = 0` and `c'(0) = 0` (a right derivative);
* the rate `μ > 0` at which new firms start, the death rate `δ(θ) ≥ 0` of firms, and the rate
  `γ ≥ 0` at which a firm's productivity is redrawn from the Markov kernel `Γ₁(· | x)` on
  `[0, 1]`, which is stochastically increasing in `x` (for `x ≤ x'`, `Γ₁(z | x') ≤ Γ₁(z | x)`
  for every `z`) and has `Γ₁(0 | 0) = 1`.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, pp. 349–350. -/
structure LaborMarket where
  r : ℝ
  b : ℝ
  θlo : ℝ
  θhi : ℝ
  α : ℝ
  H : Kernel (Set.Icc θlo θhi) (Set.Icc θlo θhi)
  p : I → Set.Icc θlo θhi → ℝ
  c : ℝ → ℝ
  μ : ℝ
  δ : Set.Icc θlo θhi → ℝ
  γ : ℝ
  Γ₁ : Kernel I I
  r_pos : 0 < r
  b_nonneg : 0 ≤ b
  θlo_le_θhi : θlo ≤ θhi
  α_nonneg : 0 ≤ α
  isMarkovKernel_H : IsMarkovKernel H
  p_monotone_left : ∀ θ, Monotone fun x => p x θ
  p_monotone_right : ∀ x, Monotone (p x)
  b_lt_p_zero : ∀ θ, b < p 0 θ
  c_contDiffOn : ContDiffOn ℝ 1 c (Set.Ici 0)
  c_strictConvexOn : StrictConvexOn ℝ (Set.Ici 0) c
  c_zero : c 0 = 0
  c_hasDerivWithinAt_zero : HasDerivWithinAt c 0 (Set.Ici 0) 0
  μ_pos : 0 < μ
  δ_nonneg : ∀ θ, 0 ≤ δ θ
  γ_nonneg : 0 ≤ γ
  isMarkovKernel_Γ₁ : IsMarkovKernel Γ₁
  Γ₁_stochasticallyIncreasing :
    ∀ x x' : I, x ≤ x' → ∀ z : I, Γ₁ x' (Set.Iic z) ≤ Γ₁ x (Set.Iic z)
  Γ₁_zero : Γ₁ 0 (Set.Iic 0) = 1

namespace LaborMarket

/-- The flow revenue `n p(x, θ)` of a firm of productivity `x` with `n` employees in aggregate
state `θ`, under constant returns.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 349. -/
noncomputable def revenue (M : LaborMarket) (n : ℕ) (x : I) (θ : Set.Icc M.θlo M.θhi) : ℝ :=
  n * M.p x θ

/-- The flow cost `n p(x, θ) c(h)` of hiring at rate `n h`, that is at rate `h` per employee, for
a firm of productivity `x` with `n` employees in aggregate state `θ`.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 350. -/
noncomputable def hiringCost (M : LaborMarket) (n : ℕ) (x : I) (θ : Set.Icc M.θlo M.θhi)
    (h : ℝ) : ℝ :=
  n * M.p x θ * M.c h

/-- The rate `μ / E` at which each of `E` entrepreneurs starts a new firm. It is meant for
`E > 0`; Lean's division gives `μ / 0 = 0`.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 350. -/
noncomputable def entrepreneurSuccessRate (M : LaborMarket) (E : ℝ) : ℝ :=
  M.μ / E

end LaborMarket

/-- The productivity of a new firm, drawn uniformly from `[0, 1]`.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 350. -/
noncomputable def startupProductivity : Measure I :=
  volume

/-- A worker with expected value `W` of the current job takes an outside offer of expected value
`W'` exactly when `W ≤ W'`: the offer with the higher expected value, with ties broken toward the
outside offer.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 349. -/
def AcceptsOutsideOffer (W W' : ℝ) : Prop :=
  W ≤ W'

/-- A distribution of the unit measure of workers: `nonemployed = U` workers who are not
employed, of whom `entrepreneurs = E`, with `0 ≤ E < U`, are entrepreneurs, and the employed
workers, distributed over the productivity of their firms by the finite measure `employed`, with
`U + employed([0, 1]) = 1`.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, pp. 349–350. -/
structure WorkerDistribution where
  nonemployed : ℝ
  entrepreneurs : ℝ
  employed : Measure I
  entrepreneurs_nonneg : 0 ≤ entrepreneurs
  entrepreneurs_lt_nonemployed : entrepreneurs < nonemployed
  isFiniteMeasure_employed : IsFiniteMeasure employed
  total : nonemployed + (employed Set.univ).toReal = 1

/-- The distribution `G(x)`: the measure of workers who are not employed plus those employed at
firms with productivity strictly less than `x`. With aggregate productivity `θ`, `(θ, G)` is the
aggregate state.

Source: M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and
unemployment", Econometrica 84 (2016), 347–363, Section 2, p. 350, and Section 3.1, p. 352. -/
noncomputable def WorkerDistribution.employmentCDF (D : WorkerDistribution) (x : I) : ℝ :=
  D.nonemployed + (D.employed (Set.Iio x)).toReal

end Domains.Economics.WagePostingFirmDynamics

end
