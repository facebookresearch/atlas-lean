/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SecretaryWithAdvice
public import MathlibExt.Probability.SecretaryLP
public import MathlibExt.Analysis.Convex.LinearProgrammingDuality
public import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.ENNReal.Basic

/-!
# Linear-programming characterization of the classical secretary problem

For `n` candidates arriving in uniformly random order with no advice, the optimal win
probability equals the value of the Buchbinder--Jain--Singh linear program, is attained by a
threshold rule, and tends to `1/e` as `n → ∞`.
-/

namespace MathlibExt.Probability.SecretaryLP

open MathlibExt.Probability.SecretaryWithAdvice
open MeasureTheory Filter Topology
open scoped ENNReal

/-- **A threshold hiring rule attains the classical secretary LP value, which tends to $1/e$.** For
`n ≥ 1` candidates arriving in uniformly random order with no advice (unit signals), the optimal win
probability `secretaryWithAdvice` equals the value `secretaryLPValue n` of the linear program
`max ∑_{i=1}^n (i/n) xᵢ` subject to `xᵢ ≤ (1/i)(1 - ∑_{j<i} xⱼ)` and `xᵢ ≥ 0`. The LP optimum is
attained at a threshold-structured solution (zero before some threshold `t`, tight afterwards), and
a threshold hiring rule is admissible and attains the optimal win probability. The optimal value
tends to `1/e` as `n → ∞`.

Positions are 1-based on the page and `i.val + 1` here. Uniformly random arrival order is the
source's standing hypothesis for the classical problem, supplied here since the page leaves
the arrival law implicit; no advice is encoded by unit signals, and the random seed space is
arbitrary since a deterministic threshold rule attains the optimum.

Source: Niv Buchbinder, Kamal Jain and Mohit Singh, *Secretary Problems via Linear Programming*,
Mathematics of Operations Research 39(1) (2014); IPCO (2010).

Source: Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries with
Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726v1, Example 1,
Figure 1, Propositions 9–10 and §4. -/
public theorem_wanted classical_secretary_lp_characterization
    (n : ℕ) (hn : 0 < n)
    {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)) :
    (secretaryWithAdvice hn μ ν).val = ENNReal.ofReal (secretaryLPValue n) ∧
    (∃ x : Fin n → ℝ, secretaryLPFeasible n x ∧
      secretaryLPObjective n x = secretaryLPValue n ∧
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
        (∀ i : Fin n, i.val + 1 < t → x i = 0) ∧
        ∀ i : Fin n, t ≤ i.val + 1 →
          x i = secretaryLPBound n x i) ∧
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
      Admissible (thresholdPolicy (n := n) (R := R) t) ∧
      winProbability μ ν (thresholdPolicy (n := n) (R := R) t) =
        (secretaryWithAdvice hn μ ν).val) ∧
    Tendsto (fun k : ℕ => secretaryLPValue (k + 1)) atTop (nhds (1 / Real.exp 1))

end MathlibExt.Probability.SecretaryLP
