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
`O(n log² n / r)`.

The source's policy depends on the history, not on the current infected set alone: it computes a
crusade at the start of a segment and keeps that segment's target until the target is reached,
and it runs waiting periods during which nothing is cured. A controller with memory carries
exactly that information. `CuringController` is such a controller: a finite memory, a curing
rate for each node in each pair of an infected set and a memory, and the memory's new value
after an infection and after a cure. The controlled process is then the continuous-time Markov
chain on those pairs whose rate matrix `curingRateMatrix` this module defines, and the expected
extinction time is the mean hitting time of the pairs with an empty infected set,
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

/-- **A curing controller with memory.** A finite memory `M`, a curing rate `rate (S, m) v` for
each node `v` in each state, and the memory's new value after an infection (`onInfect`) and
after a cure (`onCure`). A controller of this shape carries the information the source's policy
uses: its memory can hold the current segment's target bag and whether a waiting period is
running, both of which the source updates at the events of the process. A policy depending only
on the current infected set is the case `M = Unit`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §3.1, p. 6, whose policy
computes a crusade at the start of a segment, keeps that segment's target fixed, and runs
waiting periods; the proof of Theorem 1, p. 10, ends a waiting period when the cut of the
infected set falls below a threshold. Carrying that information in a finite memory is derived
here; the source's own memory is finite, being a target bag and a flag. -/
structure CuringController (V : Type u) (M : Type u) where
  /-- The curing rate of each node in each state. -/
  rate : Finset V × M → V → ℝ
  /-- The memory after the node `v` is infected. -/
  onInfect : Finset V × M → V → M
  /-- The memory after the node `v` is cured. -/
  onCure : Finset V × M → V → M

/-- **The jump rate of the controlled SIS process.** For a contact network `N` and a controller
`c`, the rate of the transition from the state `(S, m)` to the state `(T, m')` is
`N.infectionRate S v` when `v ∉ S`, `T = insert v S` and `m' = c.onInfect (S, m) v`, and
`c.rate (S, m) v` when `v ∈ S`, `T = S.erase v` and `m' = c.onCure (S, m) v`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5: a susceptible node
`v` becomes infected at rate `∑_{u ∈ I(t)} w u v` and an infected node `u` is cured at rate
`ρ_u(t)`. Reading the rates, with the controller's memory, as a jump rate between states is
derived here. -/
noncomputable def curingJumpRate {M : Type u} [DecidableEq M] (N : ContactNetwork V)
    (c : CuringController V M) (s t : Finset V × M) : ℝ :=
  ∑ v, ((if v ∉ s.1 ∧ t = (insert v s.1, c.onInfect s v) then N.infectionRate s.1 v else 0) +
    (if v ∈ s.1 ∧ t = (s.1.erase v, c.onCure s v) then c.rate s v else 0))

/-- **The rate matrix of the controlled SIS process** on the states: off the diagonal the jump
rates `curingJumpRate`, and on the diagonal minus the total rate out of the state. Under a
policy its off-diagonal entries are nonnegative and its rows sum to zero, so it is a rate matrix
in the sense of `ProbabilityTheory.IsRateMatrix`; the statement below carries that fact as a
hypothesis rather than assuming it.

Source: derived here, for the process of Yi, Shan, Wang, Paré and Johansson,
arXiv:2211.06028v2, §2.2, p. 5. -/
noncomputable def curingRateMatrix {M : Type u} [Fintype M] [DecidableEq M]
    (N : ContactNetwork V) (c : CuringController V M) :
    Matrix (Finset V × M) (Finset V × M) ℝ :=
  Matrix.of fun s t =>
    if t = s then -∑ t' ∈ univ.erase s, curingJumpRate N c s t' else curingJumpRate N c s t

/-- **A controller within the budget `r`**: in every state the curing rates are a curing
allocation of `r`, that is, nonnegative and of total at most `r`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028v2, §2.2, p. 5, the budget
`∑_u ρ_u(t) ≤ r`. -/
def IsPolicy {M : Type u} (r : ℝ) (c : CuringController V M) : Prop :=
  ∀ s : Finset V × M, ContactNetwork.IsCuringAllocation r (c.rate s)

/-- **Curing under a polylogarithmic budget.** There are absolute constants `α` and `C` such
that, for every contact network on `n ≥ 2` nodes with cutwidth `𝒲` and every budget `r > 0`
with `r ≥ α 𝒲 (log₂ n)²` and `r ≥ 8 d_max log₂ n`, some controller within the budget drives the
epidemic to extinction in expected time at most `C n (log₂ n)² / r` from every initial infected
set: the mean hitting time of the states whose infected set is empty, from that set with the
controller's initial memory.

The controller has a memory, so the policy is history-dependent, as the source's is: the
information its memory carries, the segment's target and whether a waiting period is running,
is exactly what the source's policy uses, and the process stays a Markov chain on the pairs.
Nothing here restricts the policy to the current infected set. The memory is finite and carries
the discrete measurable structure, in which every set is measurable, as the chain's state space
needs: the mean hitting time is then an integral of a measurable function, and the repository's
results identifying it apply. A coarser structure would leave `∫⁻` a lower integral, which a
controller could make small without curing along any crusade. The source's own memory is
finite, holding the current segment's target and whether a waiting period is running.

The constants come before the network, so they do not depend on it, which is what the source's
"fixed constant" and `O(n log² n / r)` ask for. The restriction to `n ≥ 2` excludes the one-node
network, where `(log 1)² = 0` would make the bound `0` while curing one infected node takes
expected time at least `1 / r`. The logarithms are to base two, as the source's proof of its
Theorem 1 writes them; the constant `8` is fixed there, so its base cannot be absorbed into a
constant.

This statement asks only for the existence of a controller with the bound, as the Lean statement
of the approximation of the impedance, `width_order_le_log_sq`, asks only for the width of a
constructed order: the source's claim that its policy is computable in polynomial time is not
part of it, there being no model here of the running time of a policy.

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
        ∃ (M : Type u) (_ : Fintype M) (_ : DecidableEq M) (_ : MeasurableSpace M)
          (_ : DiscreteMeasurableSpace M) (c : CuringController V M) (m₀ : M),
          IsPolicy r c ∧
          ∃ hQ : IsRateMatrix (curingRateMatrix N c), ∀ S₀ : Finset V,
            ∫⁻ ω, ctmcHittingTime (curingRateMatrix N c) (S₀, m₀) {s | s.1 = ∅} ω
                ∂ctmcInputMeasure hQ ≤
              ENNReal.ofReal
                (C * Fintype.card V * Real.logb 2 (Fintype.card V) ^ 2 / r)

end WantedExt.Biology.Epidemiology.ImpedanceCuringWanted
