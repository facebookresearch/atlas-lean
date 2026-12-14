/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.RelationalContractWanted
import all WantedExt.Economics.RelationalContractWanted

/-!
# Stationary relational contracts

Stationary contracts, and the continuation of a contract after a public history, in the model of
relational contracts of `WantedExt.Economics.RelationalContractWanted`. A contract is stationary
if, almost surely on the path of play, the agent accepts at every date, the total payment is
$w + b(\varphi)$ for the date's performance signal $\varphi$ and the effort is $e(\theta)$ for the
date's cost parameter $\theta$, for fixed $w$, $b$ and $e$; as in the source, a contract that never
trades is not stationary. The wanted statements say that an optimal contract can be taken
stationary when some optimal contract has the agent accept the first offer, and that every
optimal stationary contract has a stationary counterpart with the same equilibrium play whose
continuation after every public history is optimal.

## References

* [J. Levin, *Relational incentive contracts*][levin2003relational]
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace WantedExt.Economics.RelationalContracts

open MeasureTheory

/-- **Stationary relational contract.** A contract $C$ is stationary if there are $w \in \mathbb R$,
$b : \Phi \to \mathbb R$ and $e : \Theta \to \mathcal E$, where $\Phi$ is the set `Signal M` of
performance signals, such that for almost every path $x$ of play from the empty public history
(under `trajectory M C.2 []`) and every date $n$, the last round of $x(n + 1)$, which is the round
played at date $n$, is accepted, with some cost parameter $\theta_n$, effort $e_n$ and benefit
$y_n$, and has total payment $W_n = w + b(\varphi_n)$, where $\varphi_n$ is the performance signal
`signal M θₙ eₙ yₙ`, and effort $e_n = e(\theta_n)$. No measurability is required of $b$ or $e$.

So on almost every path the agent accepts at every date, and a contract that never trades is not
stationary. This is the source's reading: there the cost parameter, effort, performance outcome
and total payment of a date exist only once the agent accepts the offer, and a stationary contract
pays $W(\varphi) = w + b(\varphi)$ and has effort $e(\theta)$ in every period.

Source: [J. Levin, *Relational incentive contracts* (Section II, Definition 1,
p. 840)][levin2003relational]. -/
def IsStationary (M : Agency) (C : PublicPlan M × Realization M) : Prop :=
  ∃ (w : ℝ) (b : Signal M → ℝ) (e : Theta M → Effort M),
    ∀ᵐ x ∂trajectory M C.2 [], ∀ n : ℕ, ∀ r ∈ (x (n + 1)).getLast?,
      ∃ v ∈ r.2.1, r.2.2 = w + b (signal M v.1 v.2.1 v.2.2) ∧ v.2.1 = e v.1

/-- **Continuation of a relational contract.** The continuation of a contract $C$ after a public
history $h$ is the contract that prescribes at each public history $h'$ what $C$ prescribes at the
public history `h ++ h'`: the offer, acceptance, effort and payment decisions of its plan at $h'$
are those of the plan `C.1` at `h ++ h'`; its strategies at $h'$, after any rounds played since
$h'$, are those of `C.2.profile` at `h ++ h'` after the same rounds; and its period kernel at
$h'$ is `C.2.period (h ++ h')`.

Source: [J. Levin, *Relational incentive contracts* (Section II, the definition of a strongly
optimal contract, p. 841)][levin2003relational]. -/
def continuation (M : Agency) (C : PublicPlan M × Realization M) (h : History M) :
    PublicPlan M × Realization M where
  fst.offer h' := C.1.offer (h ++ h')
  fst.accept h' := C.1.accept (h ++ h')
  fst.effort h' := C.1.effort (h ++ h')
  fst.principalPay h' := C.1.principalPay (h ++ h')
  fst.agentPay h' := C.1.agentPay (h ++ h')
  snd.profile.principal.offer h' := C.2.profile.principal.offer (h ++ h')
  snd.profile.principal.pay h' := C.2.profile.principal.pay (h ++ h')
  snd.profile.agent.accept h' := C.2.profile.agent.accept (h ++ h')
  snd.profile.agent.effort h' := C.2.profile.agent.effort (h ++ h')
  snd.profile.agent.pay h' := C.2.profile.agent.pay (h ++ h')
  snd.period h' := C.2.period (h ++ h')
  snd.markov h' := C.2.markov (h ++ h')
  snd.period_eq h' := C.2.period_eq (h ++ h')

/-- **Optimal relational contracts can be taken stationary.** Let $M$ be a model of relational
contracts satisfying `IsAgency M`, and call a contract optimal if it lies in the optimal-contract
set of `relationalContract M hM` (its third component), the set of contracts $C$ with
`IsOptimal M C`. If some optimal contract $C$ has the agent accept the principal's offer at the
empty public history, `C.1.accept [] (C.1.offer []) = true`, then some optimal contract is
stationary (`IsStationary`).

The source's Theorem 2 has no hypothesis on the offer at the empty public history; it is added
here. The source's proof starts from an optimal contract whose initial offer is accepted.

Source: [J. Levin, *Relational incentive contracts* (Section II, Theorem 2, p. 840, with the proof
in Appendix A, Lemma 1, pp. 847–849)][levin2003relational]. -/
public theorem_wanted exists_optimal_isStationary_of_accepts (M : Agency) (hM : IsAgency M) :
    (∃ C ∈ (❰relationalContract❱ M hM).val.2.2, C.1.accept [] (C.1.offer []) = true) →
      ∃ C ∈ (❰relationalContract❱ M hM).val.2.2, IsStationary M C

/-- **Optimal stationary relational contracts can be taken strongly optimal.** Let $M$ be a model
of relational contracts satisfying `IsAgency M`, and call a contract optimal if it lies in the
optimal-contract set of `relationalContract M hM` (its third component), the set of contracts $C$
with `IsOptimal M C`. For every optimal stationary (`IsStationary`) contract $C$ there is a
stationary contract $C'$ that is strongly optimal, that is, its continuation `continuation M C' h`
after every public history $h$ is optimal, and that has the same equilibrium behavior as $C$: the
paths of play from the empty public history under $C'$ and under $C$ have the same law,
`trajectory M C'.2 [] = trajectory M C.2 []`, where a path records at each date the offer, the
cost parameter, effort and benefit if the offer is accepted, and the transfer.

Source: [J. Levin, *Relational incentive contracts* (Section II, the definition of a strongly
optimal contract and Corollary 1, p. 841, with the proof in Appendix A,
pp. 849–850)][levin2003relational]. -/
public theorem_wanted exists_stronglyOptimal_isStationary (M : Agency) (hM : IsAgency M) :
    ∀ C ∈ (❰relationalContract❱ M hM).val.2.2, IsStationary M C →
      ∃ C' : PublicPlan M × Realization M, IsStationary M C' ∧
        (∀ h : History M, continuation M C' h ∈ (❰relationalContract❱ M hM).val.2.2) ∧
        trajectory M C'.2 [] = trajectory M C.2 []

end WantedExt.Economics.RelationalContracts
