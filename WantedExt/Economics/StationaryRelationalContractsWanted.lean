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
date's cost parameter $\theta$, for fixed $w$, $b$ and $e$. In particular, a contract that never
trades is not stationary. The two definitions are private: they serve only to state the wanted
statements, which say that an optimal contract can be taken stationary when some optimal contract
has the agent accept the first offer, and that every optimal stationary contract has a stationary
counterpart with the same equilibrium play whose continuation after every public history is
optimal.

## References

* [J. Levin, *Relational incentive contracts*][levin2003relational] (not read; unverified)
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace WantedExt.Economics.RelationalContracts

open MeasureTheory

/-- **Stationary relational contract.** A contract $C$ is stationary if there are $w \in \mathbb R$,
$b : \Phi \to \mathbb R$ and $e : \Theta \to \mathcal E$, where $\Phi$ is the set of performance
signals, $\Theta$ the set of cost parameters and $\mathcal E$ the set of admissible efforts, such
that for almost every path of play from the empty public history, under the law of play that $C$
induces, and every date $n$, the round played at date $n$ is accepted, with some cost parameter
$\theta_n$, effort $e_n$ and benefit $y_n$, and has total payment $W_n = w + b(\varphi_n)$, where
$\varphi_n$ is the performance signal of that round (its benefit $y_n$, together with $\theta_n$ if
the model makes the cost parameter observable and $e_n$ if it makes effort observable), and effort
$e_n = e(\theta_n)$. A contract is a public plan together with the realization of play it
induces. No measurability is required of $b$ or $e$.

Source: [J. Levin, *Relational incentive contracts* (Section II, Definition 1,
p. 840)][levin2003relational] (not read; unverified). In the source, the cost parameter, effort,
performance outcome and total payment of a date exist only once the agent accepts the offer
(Section I, pp. 838–839) (not read; unverified), and a stationary contract pays
$W(\varphi) = w + b(\varphi)$ and has effort $e(\theta)$ in every period (Section II,
p. 840) (not read; unverified). -/
private def IsStationary (M : Agency) (C : PublicPlan M × Realization M) : Prop :=
  ∃ (w : ℝ) (b : Signal M → ℝ) (e : Theta M → Effort M),
    ∀ᵐ x ∂trajectory M C.2 [], ∀ n : ℕ, ∀ r ∈ (x (n + 1)).getLast?,
      ∃ v ∈ r.2.1, r.2.2 = w + b (signal M v.1 v.2.1 v.2.2) ∧ v.2.1 = e v.1

/-- **Continuation of a relational contract.** The continuation of a contract $C$ after a public
history $h$ is the contract that prescribes at each public history $h'$ what $C$ prescribes at the
public history $h h'$, the history $h$ followed by $h'$: the offer, acceptance, effort and payment
decisions of its public plan at $h'$ are those of the public plan of $C$ at $h h'$; the strategies
of the principal and the agent at $h'$, after any rounds played since $h'$, are those of $C$ at
$h h'$ after the same rounds; and its law of play for the period at $h'$ is that of $C$ at
$h h'$.

Source: [J. Levin, *Relational incentive contracts* (Section II, the definition of a strongly
optimal contract, p. 841)][levin2003relational] (not read; unverified). -/
private def continuation (M : Agency) (C : PublicPlan M × Realization M) (h : History M) :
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
contracts between a principal and an agent satisfying the model's standing assumptions (a discount
factor $\delta \in [0, 1)$; cost parameters in an interval $\Theta = [\underline\theta, \bar\theta]$
and benefits in an interval $[\underline y, \bar y]$; admissible efforts forming a measurable subset
of $[0, \bar e]$ that contains $0$; a jointly measurable cost that is nondecreasing in effort and
vanishes at zero effort; a benefit distribution for each effort, given by a Markov kernel; a
distribution of the cost parameter giving positive mass to every nonempty open set; and, for each
cost parameter, a greatest surplus over efforts that exceeds the sum $\bar u + \bar\pi$ of the
outside options, while zero effort gives surplus at most $\bar u + \bar\pi$), and call a contract
optimal if it lies in the model's set of optimal contracts: the self-enforcing contracts whose
initial joint payoff no self-enforcing contract exceeds. If some optimal contract $C$ has the agent
accept the principal's offer at the empty public history (the public plan of $C$ accepts its own
offer there), then some optimal contract is stationary: on almost every path of play the agent
accepts at every date, and the total payment and the effort follow fixed rules $w + b(\varphi)$ and
$e(\theta)$ of the date's performance signal $\varphi$ and cost parameter $\theta$.

Source: [J. Levin, *Relational incentive contracts* (Section II, Theorem 2, p. 840, with the proof
in Appendix A, Lemma 1, pp. 847–849)][levin2003relational] (not read; unverified). The source does
not state the hypothesis on the offer at the empty public history, which is added here, and its
proof starts from an optimal contract whose initial offer is accepted (Section II, Theorem 2,
p. 840; Appendix A, pp. 847–849) (not read; unverified). -/
public theorem_wanted exists_optimal_isStationary_of_accepts (M : Agency) (hM : IsAgency M) :
    (∃ C ∈ (❰relationalContract❱ M hM).val.2.2, C.1.accept [] (C.1.offer []) = true) →
      ∃ C ∈ (❰relationalContract❱ M hM).val.2.2, IsStationary M C

/-- **Optimal stationary relational contracts can be taken strongly optimal.** Let $M$ be a model of
relational contracts between a principal and an agent satisfying the model's standing assumptions (a
discount factor $\delta \in [0, 1)$; cost parameters in an interval
$\Theta = [\underline\theta, \bar\theta]$ and benefits in an interval $[\underline y, \bar y]$;
admissible efforts forming a measurable subset of $[0, \bar e]$ that contains $0$; a jointly
measurable cost that is nondecreasing in effort and vanishes at zero effort; a benefit distribution
for each effort, given by a Markov kernel; a distribution of the cost parameter giving positive mass
to every nonempty open set; and, for each cost parameter, a greatest surplus over efforts that
exceeds the sum $\bar u + \bar\pi$ of the outside options, while zero effort gives surplus at most
$\bar u + \bar\pi$), and call a contract optimal if it lies in the model's set of optimal contracts:
the self-enforcing contracts whose initial joint payoff no self-enforcing contract exceeds. For
every optimal stationary contract $C$ (on almost every path of play the agent accepts at every date,
and the total payment and the effort follow fixed rules $w + b(\varphi)$ and $e(\theta)$ of the
date's performance signal $\varphi$ and cost parameter $\theta$) there is a stationary contract $C'$
that is strongly optimal, that is, its continuation after every public history $h$ (the contract
that prescribes at each public history $h'$ what $C'$ prescribes at $h$ followed by $h'$) is
optimal, and that has the same equilibrium behavior as $C$: the paths of play from the empty public
history under $C'$ and under $C$ have the same law, where a path records at each date the offer, the
cost parameter, effort and benefit if the offer is accepted, and the transfer.

Source: [J. Levin, *Relational incentive contracts* (Section II, the definition of a strongly
optimal contract and Corollary 1, p. 841, with the proof in Appendix A,
pp. 849–850)][levin2003relational] (not read; unverified). -/
public theorem_wanted exists_stronglyOptimal_isStationary (M : Agency) (hM : IsAgency M) :
    ∀ C ∈ (❰relationalContract❱ M hM).val.2.2, IsStationary M C →
      ∃ C' : PublicPlan M × Realization M, IsStationary M C' ∧
        (∀ h : History M, continuation M C' h ∈ (❰relationalContract❱ M hM).val.2.2) ∧
        trajectory M C'.2 [] = trajectory M C.2 []

end WantedExt.Economics.RelationalContracts
