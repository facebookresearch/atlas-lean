/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace MathlibExt.Economics.StoleZwiebelWageWanted

open Filter
open scoped Topology

/-- Notation for the firm's output `p * x * F n` at employment `n`: the aggregate
state `p` times idiosyncratic productivity `x` times the production function `F`. -/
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
together with the wage-bill boundary condition `lim_{n → 0+} w n * n = 0`.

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

namespace MetaMathlibExt

/-- **Nash sharing with the surplus recursions gives the Stole–Zwiebel wage equation.**
All quantities are real. Let $\eta,\beta,q\in(0,1)$, $c\ge 0$ and $f\in[0,1]$. The marginal
product $M$, expected hiring cost saved $T$ and expected marginal surplus in the freeze region $I$
are supplied numbers. If $J=M-w-w_n n+\beta(T+I)$, $\Upsilon=b+\beta U'+\beta f\eta c/((1-\eta)q)$,
$W=w+\beta U'+\beta\eta(T+I)/(1-\eta)$ and $(1-\eta)(W-\Upsilon)=\eta J$, then
$w=\eta(M-w_n n+\beta f c/q)+(1-\eta)b$.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and
unemployment flows", *American Economic Journal: Macroeconomics* 5(1):1–48 (2013),
Mathematical Appendix, proof of Proposition 1, equations (A1), (A3), (A5), (A6), and (A7).
https://doi.org/10.1257/mac.5.1.1 -/
theorem_wanted stoleZwiebel_wage_eq_of_nash_sharing
    (η β c q f b M T I U' w w_n n J W Υ : ℝ)
    (hη_pos : 0 < η) (hη_lt_one : η < 1)
    (hβ_pos : 0 < β) (hβ_lt_one : β < 1)
    (hc_nonneg : 0 ≤ c)
    (hq_pos : 0 < q) (hq_lt_one : q < 1)
    (hf_nonneg : 0 ≤ f) (hf_le_one : f ≤ 1)
    (hJ : J = M - w - w_n * n + β * T + β * I)
    (hΥ : Υ = b + β * U' + β * f * (η / (1 - η)) * (c / q))
    (hW : W = w + β * U' + β * (η / (1 - η)) * T +
      β * (η / (1 - η)) * I)
    (hNash : (1 - η) * (W - Υ) = η * J) :
    w = η * (M - w_n * n + β * f * (c / q)) + (1 - η) * b

end MetaMathlibExt
