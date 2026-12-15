/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImpedanceCuring
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime

/-!
# Curing an SIS epidemic under a polylogarithmic budget

Under a curing budget exceeding the cutwidth of the contact network by a polylogarithmic
factor, a curing policy within that budget drives the epidemic to extinction in expected time
`O(n log² n / r)`. The controlled process is the continuous-time Markov chain on the infected
sets whose rate matrix `curingRateMatrix` this module defines: a susceptible node is infected at
the rate of its infected neighbours, and an infected node is cured at the rate the policy gives
it in the current state. Its expected extinction time is the mean hitting time of the empty set,
`ProbabilityTheory.ctmcHittingTime` integrated against `ctmcInputMeasure`.

The vocabulary of networks, cuts, crusades, impedance and fair impedance is
`Domains.Biology.Epidemiology.ImpedanceCuring` and
`MathlibExt.Combinatorics.Graph.Impedance`, and the polylogarithmic approximation of the
impedance is `MathlibExt.Combinatorics.Graph.Impedance.width_order_le_log_sq`.

## References

* Yuhao Yi, Liren Shan, Shijie Wang, Philip E. Paré and Karl H. Johansson, *Dynamic Curing and
  Network Design in SIS Epidemic Processes*, arXiv:2211.06028v2: §2.2, p. 5, for the process and
  the budget; §3.1, p. 6, for the CURE policy; Theorem 1, p. 8, and its proof, p. 10, for the
  curing policy and its expected extinction time.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ImpedanceCuringWanted

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Combinatorics.Graph.Impedance
open Domains.Biology.Epidemiology.ImpedanceCuring

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The jump rate of the controlled SIS process.** For a contact network `N` and a policy `ρ`
giving, in each infected set, a curing rate to each node, the rate of the transition from the
infected set `S` to the infected set `T` is `N.infectionRate S v` when `T = insert v S` for a
susceptible `v`, and `ρ S v` when `T = S.erase v` for an infected `v`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5: a susceptible node
`v` becomes infected at rate `∑_{u ∈ I(t)} w u v` and an infected node `u` is cured at rate
`ρ_u(t)`. Reading the rates as a jump rate between infected sets is derived here. -/
noncomputable def curingJumpRate (N : ContactNetwork V) (ρ : Finset V → V → ℝ)
    (S T : Finset V) : ℝ :=
  ∑ v, ((if v ∉ S ∧ T = insert v S then N.infectionRate S v else 0) +
    (if v ∈ S ∧ T = S.erase v then ρ S v else 0))

/-- **The rate matrix of the controlled SIS process** on the infected sets: off the diagonal the
jump rates `curingJumpRate`, and on the diagonal minus the total rate out of the state. Under a
policy its off-diagonal entries are nonnegative and its rows sum to zero, so it is a rate matrix
in the sense of `ProbabilityTheory.IsRateMatrix`; the statement below carries that fact as a
hypothesis rather than assuming it.

Source: derived here, for the process of Yi, Shan, Wang, Paré and Johansson,
arXiv:2211.06028v2, §2.2, p. 5. -/
noncomputable def curingRateMatrix (N : ContactNetwork V) (ρ : Finset V → V → ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T =>
    if T = S then -∑ T' ∈ univ.erase S, curingJumpRate N ρ S T' else curingJumpRate N ρ S T

/-- **A curing policy within the budget `r`**: in every infected set the curing rates are a
curing allocation of `r`, that is, nonnegative and of total at most `r`.

The source's own policy is not of this form: it depends on the history, through the target of
the segment it is in, which §3.1 computes from the infected bag at the moment the segment
starts, and through whether a waiting period is running, which the proof of Theorem 1 ends only
when `c(I(t))` has fallen below a threshold. For one infected set it may therefore wait or cure
according to the history. The bound below, for a policy depending on the current infected set
alone, is not proved in the source.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5, the budget
`∑_u ρ_u(t) ≤ r`; §3.1, p. 6, for the policy's segments and waiting periods. Restricting the
allocation to a function of the current infected set is derived here. -/
def IsPolicy (r : ℝ) (ρ : Finset V → V → ℝ) : Prop :=
  ∀ S : Finset V, ContactNetwork.IsCuringAllocation r (ρ S)

/-- **Curing under a polylogarithmic budget.** There are absolute constants `α` and `C` such
that, for every contact network on `n ≥ 2` nodes with cutwidth `𝒲` and every budget `r > 0`
with `r ≥ α 𝒲 (log₂ n)²` and `r ≥ 8 d_max log₂ n`, some policy within the budget drives the
epidemic to extinction in expected time at most `C n (log₂ n)² / r` from every initial infected
set: the mean hitting time of the empty set by the controlled chain.

The constants come before the network, so they do not depend on it, which is what the source's
"fixed constant" and `O(n log² n / r)` ask for. The restriction to `n ≥ 2` excludes the one-node
network, where `(log 1)² = 0` would make the bound `0` while curing one infected node takes
expected time at least `1 / r`. The logarithms are to base two, as the source's proof of its
Theorem 1 writes them; the constant `8` is fixed there, so its base cannot be absorbed into a
constant.

This statement asks only for the existence of a policy with the bound, as the Lean statement of
the approximation of the impedance, `width_order_le_log_sq`, asks only for the width of a
constructed order: the source's claim that its policy is computable in polynomial time is not
part of it, there being no model here of the running time of a policy. The source's policy also
depends on the history, as `IsPolicy` records; for the expected time to reach the empty set, a
policy depending on the current infected set alone is no worse, but the source proves the bound
only for its own.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, Theorem 1, p. 8: "Given a graph
`G`, suppose the curing budget `r ≥ max{α𝒲 log² n, 8 d_max log n}`, where `𝒲` is the cutwidth of
graph `G` and `α` is a fixed constant. Then, there exists a polynomial-time curing algorithm
such that the expected extinction time is at most `O(n log² n/r)`"; its proof, p. 10, which
assumes `r ≥ α𝒲 log₂² n` and `r ≥ 8 d_max log₂ n`. -/
theorem_wanted exists_policy_lintegral_extinctionTime_le :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V],
        2 ≤ Fintype.card V → ∀ (N : ContactNetwork V) (r : ℝ), 0 < r →
        α * cutwidth N.w * Real.logb 2 (Fintype.card V) ^ 2 ≤ r →
        8 * N.maxDegree * Real.logb 2 (Fintype.card V) ≤ r →
        ∃ ρ : Finset V → V → ℝ, IsPolicy r ρ ∧
          ∃ hQ : IsRateMatrix (curingRateMatrix N ρ), ∀ S₀ : Finset V,
            ∫⁻ ω, ctmcHittingTime (curingRateMatrix N ρ) S₀ {∅} ω ∂ctmcInputMeasure hQ ≤
              ENNReal.ofReal
                (C * Fintype.card V * Real.logb 2 (Fintype.card V) ^ 2 / r)

end WantedExt.Biology.Epidemiology.ImpedanceCuringWanted
