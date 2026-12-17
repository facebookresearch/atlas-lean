/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination


/-!
# Stole–Zwiebel wages from Nash sharing

This module derives the wage equation from three scalar surplus recursions and Nash sharing.

## Main results

* `MetaMathlibExt.stoleZwiebel_wage_eq_of_nash_sharing`: the recursions and Nash sharing
  imply the Stole–Zwiebel wage equation.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and
unemployment flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1 (version read: the peer-reviewed version in the
University of Edinburgh repository,
https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf).
The result uses the Mathematical Appendix, proof of Proposition 1, equations (A1), (A3),
(A5), (A6), and (A7).
-/

@[expose] public section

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
public theorem stoleZwiebel_wage_eq_of_nash_sharing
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
    := by
  have _ := hη_pos
  have _ := hβ_pos
  have _ := hβ_lt_one
  have _ := hc_nonneg
  have _ := hq_lt_one
  have _ := hf_nonneg
  have _ := hf_le_one
  rw [hJ, hΥ, hW] at hNash
  linear_combination (norm := skip) hNash
  field_simp [(sub_ne_zero.mpr (ne_of_gt hη_lt_one)), (ne_of_gt hq_pos)]
  ring

end MetaMathlibExt
