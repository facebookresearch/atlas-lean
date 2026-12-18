/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Complex-balanced stochastic mass-action systems are non-explosive

A continuous-time Markov chain on a countable state space `σ` with jump rates `q(x, y) ≥ 0`
(`x ≠ y`) and total rates `q(x) = ∑_{y ≠ x} q(x, y) < ∞` is realized by its jump chain and
holding times: the jump chain `(Y_n)` is a Markov chain with transition probabilities
`q(x, y)/q(x)` (and stays put at absorbing states, `q(x) = 0`), and, given it, independent
exponential clocks `E_n` of rate `1` give the holding times `E_n / q(Y_n)` and the jump times
`T_n = ∑_{k < n} E_k / q(Y_k)`. The process is non-explosive if `T_n → ∞` almost surely.

**Theorem 2** (Anderson–Cappelletti–Koyama–Kurtz 2018). Suppose the rates satisfy Condition 1
(`0 ≤ q(x, y) < ∞`, `q(y) < ∞` for each `y`, `sup_y q(y, x) < ∞` for each `x`), and that a
probability distribution `π` is a constant solution of the forward equation,
`∑_{y ≠ x} π(y) q(y, x) = π(x) q(x)` for every `x` (equation (3)), with
`∑_x π(x) q(x) < ∞` (condition (13)). Then the process is non-explosive whenever the support of
the initial distribution is contained in the support of `π`.

**Theorem 3** (Anderson–Cappelletti–Koyama–Kurtz 2018). For any initial distribution,
complex-balanced stochastic mass-action systems are non-explosive.

For Theorem 3, a reaction network `N` on finitely many species `S` has reactions `y_r → y'_r` with
complexes in `ℕ^S` and rate constants `κ_r > 0`; its stochastic mass-action system is the chain
`StochasticCRNRegeneration.massAction N κ` of `Domains.Biology.Dynamics.StochasticCRNRegeneration`,
with the mass-action propensities `κ_r ∏_s x_s! / (x_s - y_{r,s})!` (`SystemsBiology.propensity`),
realized by its jump chain and holding times (`StochasticCRN.inputMeasure`,
`StochasticCRN.jumpTime`). The system is complex balanced if some `c` with all entries positive
satisfies `ReactionNetwork.IsComplexBalanced` (`Domains.Biology.Dynamics.ComplexBalanced`): at
every complex `z`, `∑_{r : y_r = z} κ_r c^{y_r} = ∑_{r : y'_r = z} κ_r c^{y_r}`; such a `c` is a
positive equilibrium, so this is the source's Definition 4. Theorem 3 is stated for every
initial state, which covers every initial distribution. This is the assumption that
`StochasticCRNRegeneration` records as unproved ("a drift bound is assumed").

Conventions. As in `Domains.Biology.Dynamics.StochasticCRNNonExplosion`, absorbing states
(total rate `0`) are padded with a fictitious self-loop of rate `1`: the chain stays put and the
holding time is a rate-`1` exponential clock. Jump times therefore count jump–hold clock epochs,
including the fictitious ones, and diverge almost surely from an absorbing state even though the
state never changes; this does not affect explosion. For Theorem 2 the countable-state chain uses
the generic jump–hold construction `StochasticCRNNonExplosion.JumpHold` (i.i.d. steps with the
jump kernel and rate-`1` exponential clocks), with the jump kernel given by the rates `q` and
holding rate `q(x)` (or `1` at an absorbing state); it is stated for every initial state in the
support of `π`, which covers every initial distribution supported there.

Sources: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Sections 3–4, Condition 1, equations (3) and (13), Definitions 1, 3 and 4, Theorems 2
and 3 (arXiv:1708.09356).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Domains.Biology.Biophysics.ComplexBalancedNonExplosionAeTendstoJumpTimeOfStationary

@[expose] public section

namespace WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.Dynamics MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

variable {σ : Type*} [DecidableEq σ]

open ComplexBalanced StochasticCRNRegeneration

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex-balanced stochastic mass-action systems are non-explosive** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 3). Let `N` have finitely many species and reactions, let all rate
constants `κ r` be positive, and suppose the deterministic mass-action system is complex balanced
(`N.IsComplexBalanced κ c`) at some `c` with all entries positive. Then the stochastic
mass-action chain `massAction N κ` (`StochasticCRNRegeneration.massAction`, with absorbing
states padded by a rate-`1` fictitious self-loop) is non-explosive from every initial state `x₀`:
almost surely under its step law `inputMeasure`, its jump times `jumpTime x₀` tend to infinity.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 3. -/
theorem_wanted ae_tendsto_jumpTime_of_isComplexBalanced (N : ReactionNetwork S ρ)
    {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (hcb : N.IsComplexBalanced κ c) (x₀ : S → ℕ) :
    ∀ᵐ ω ∂(massAction N κ fun r => (hκ r).le).inputMeasure,
      Tendsto ((massAction N κ fun r => (hκ r).le).jumpTime x₀ ω) atTop atTop

end WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted
