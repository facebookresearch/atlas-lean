/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace MathlibExt.Economics.StoleZwiebelWageWanted

open Filter
open scoped Topology

/-- Notation for the firm's output `p * x * F n` at employment `n`: the aggregate
state `p` times idiosyncratic productivity `x` times the production function `F`.
Used in the docstring below; the declaration writes the product out. -/
def firmOutput (p x : ℝ) (F : ℝ → ℝ) (n : ℝ) : ℝ :=
  p * x * F n

/-- The wage-bill boundary condition: the wage bill `w n * n` tends to `0` as
employment `n` tends to `0` from above. This is the second conjunct of the
characterization in `stoleZwiebelWageEquation`. -/
def satisfiesWageBillBoundary (w : ℝ → ℝ) : Prop :=
  Tendsto (fun n => w n * n) (𝓝[>] 0) (𝓝 0)

/-- **Stole–Zwiebel wage equation.** A firm with `n > 0` workers, aggregate state `p > 0`
and idiosyncratic productivity `x > 0` produces `p * x * F n`, where the production
function `F` is twice differentiable with `F' > 0` and `F'' ≤ 0`. Vacancies cost `c ≥ 0`
each and are filled with probability `q ∈ (0, 1)`; unemployed workers find a job with
probability `f ∈ [0, 1]` and have flow value `b`; the discount factor is `β ∈ (0, 1)`
and workers' bargaining power is `η ∈ (0, 1]`. A differentiable wage schedule `w`, for
given `(p, x)`, solves the equation when
`w n = η * (p * x * F' n - w' n * n + β * f * c / q) + (1 - η) * b` for all `n > 0`
together with the wage-bill boundary condition `lim_{n → 0+} w n * n = 0`,
under Stole–Zwiebel bargaining (Nash bargaining over the marginal surplus with each
worker treated as marginal).

`F` and `w` are total functions on `ℝ` with every regularity and sign condition imposed
on `(0, ∞)`; under the differentiability hypotheses `deriv` is the ordinary derivative
there, and `q > 0` makes `c / q` ordinary division.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and
unemployment flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1 (version read: the peer-reviewed version in the
University of Edinburgh repository,
https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf):
Section I (the firm's problem and Stole–Zwiebel bargaining), equation (9) and footnote 16
(the boundary condition). The source derives equation (9) from the bargaining problem in
its Proposition 1, under its Assumption 1 on the class of wage bargains and using its
Proposition 2, whose proof is in an online appendix; that derivation is not stated here. -/
def_wanted stoleZwiebelWageEquation
    (p x c q f b β η : ℝ) (F w : ℝ → ℝ)
    (hp : 0 < p) (hx : 0 < x)
    (hF_diff : DifferentiableOn ℝ F (Set.Ioi 0) ∧
      DifferentiableOn ℝ (deriv F) (Set.Ioi 0))
    (hF_pos : ∀ n ∈ Set.Ioi 0, 0 < deriv F n)
    (hF_conc : ∀ n ∈ Set.Ioi 0, deriv (deriv F) n ≤ 0)
    (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 1) (hf : f ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioc 0 1)
    (hw : DifferentiableOn ℝ w (Set.Ioi 0)) :
    { solves : Prop // solves ↔
      (∀ n ∈ Set.Ioi 0,
        w n = η * (p * x * deriv F n - deriv w n * n + β * f * c / q) +
          (1 - η) * b) ∧ satisfiesWageBillBoundary w }

end MathlibExt.Economics.StoleZwiebelWageWanted
