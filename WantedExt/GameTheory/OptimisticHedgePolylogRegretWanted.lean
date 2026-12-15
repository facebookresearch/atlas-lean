/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.Regret
public import WantedExt.GameTheory.OptimisticHedgeWanted
import all WantedExt.GameTheory.OptimisticHedgeWanted

/-!
# Optimistic Hedge achieves polylogarithmic individual regret in general-sum games

If all `m` players of a finite general-sum normal-form game with `n` actions each and losses in
`[0, 1]` run Optimistic Hedge (`MathlibExt.GameTheory.OptimisticHedge.optimisticHedge`) with the
constant step size `η = c / (m log⁴ T)` for a suitable absolute constant `c`, then every player's
external regret after `T` rounds is `O(m log n log⁴ T)`, and the empirical distribution of play is
an `O(m log n log⁴ T / T)`-approximate coarse correlated equilibrium. The statement is wanted.

## Main statements

* `exists_externalRegret_le_polylog_and_isCoarseCorrelatedEq`: both bounds, with absolute
  constants.

## References

* [C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
  Games* (Theorem 3.1 and Lemmas 4.1 and 4.2; §1, after Theorem 1.1, for the coarse correlated
  equilibrium)][daskalakis2021nearoptimal]
-/

@[expose] public section

namespace MathlibExt.GameTheory.OptimisticHedge

open scoped BigOperators
open MathlibExt.GameTheory.Regret (externalRegret)
open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)

/-- **Optimistic Hedge achieves polylogarithmic individual regret in general-sum games.**
There are real constants $c > 0$ and $C > 0$ such that the following holds for all $m \ge 1$,
$n \ge 1$, $T \ge 2$ and every finite normal-form game of $m$ players in which every player has
the same $n$ actions and player $i$ incurs the loss $u_i(s) \in [0, 1]$ at each pure profile $s$,
with no other condition on the losses (the game is general-sum). Let every player run Optimistic
Hedge (`optimisticHedge`) with the constant step size $\eta = c / (m \log^4 T)$, where $\log$ is
the natural logarithm: player $i$'s first mixed strategy $x_i^1$ is uniform, its expected loss
vector in round $t \ge 1$ is $\ell_i^t(a) = \sum_{s : s_i = a} u_i(s) \prod_{j \ne i} x_j^t(s_j)$,
with $\ell_i^0 = 0$, and, for $t \ge 1$, $x_i^{t+1}(a)$ is proportional to
$x_i^t(a) \exp(-\eta (2 \ell_i^t(a) - \ell_i^{t-1}(a)))$. Then every player $i$ has external
regret at most $C m \log n \log^4 T$ after $T$ rounds:

$$\sum_{t=1}^{T} \sum_a x_i^t(a)\, \ell_i^t(a) - \min_a \sum_{t=1}^{T} \ell_i^t(a)
\le C m \log n \log^4 T,$$

and the empirical distribution of play, $\mu(s) = \frac{1}{T} \sum_{t=1}^{T} \prod_j x_j^t(s_j)$,
is a coarse correlated equilibrium (`IsCoarseCorrelatedEq`) with additive error
$\varepsilon = C m \log n \log^4 T / T$: it is a probability distribution on pure profiles, and
for every player $i$ and action $a$,

$$\sum_s \mu(s)\, u_i(s) \le \sum_s \mu(s)\, u_i(a, s_{-i}) + \varepsilon.$$

The step size is taken as any real $\eta > 0$ with $\eta = c / (m \log^4 T)$, where division by
zero gives zero and $\log 0 = \log 1 = 0$; such an $\eta$ exists exactly when $m \ge 1$ and
$T \ge 2$, so these are the games and horizons the statement covers.

Source: [C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
Games* (Theorem 3.1 and Lemmas 4.1 and 4.2; §1, after Theorem 1.1, for the coarse correlated
equilibrium)][daskalakis2021nearoptimal]. The source states the coarse correlated equilibrium in
§1 without proof; it is equivalent to the regret bound by
`EmpiricalDeviations.isCoarseCorrelatedEq_expect_productDist_iff_externalRegret`. -/
public theorem_wanted exists_externalRegret_le_polylog_and_isCoarseCorrelatedEq :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ) [NeZero n] (cost : Fin m → (Fin m → Fin n) → ℝ)
        (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1) (T : ℕ) (η : ℝ) (hη : 0 < η),
        η = c / (m * Real.log T ^ 4) →
          let run := (❰optimisticHedge❱ m (fun _ => n) cost hcost η hη).1
          let x := run.1
          let loss := run.2
          (∀ i, externalRegret (fun t : Fin T => x t.val i)
              (fun t : Fin T => loss (t.val + 1) i) ≤
            C * m * Real.log n * Real.log T ^ 4) ∧
          IsCoarseCorrelatedEq cost (𝔼 t : Fin T, productDist (x t.val))
            (C * m * Real.log n * Real.log T ^ 4 / T)

end MathlibExt.GameTheory.OptimisticHedge
