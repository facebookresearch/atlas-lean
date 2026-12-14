/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.BayesianPersuasionWithSignalsWanted
import all WantedExt.Economics.BayesianPersuasionWithSignalsWanted

@[expose] public section

namespace WantedExt.Economics.PersuasionConcaveClosureWanted

open WantedExt.Economics.BayesianPersuasionWithSignalsWanted

/-- **The value of persuasion is the concave closure at the prior.** Take the model of Bayesian
persuasion `bayesianPersuasionWithSignals`: a nonempty finite state space $\Omega$, a compact
metric action space $A$ with at least two elements, a prior $\mu_0$ with $\mu_0(\omega) > 0$ for
every state, and utilities $u$ of the Receiver and $v$ of the Sender, continuous in the action
for each state, such that every action lies in $a^*(\mu)$, the set of actions maximizing
$\sum_\omega u(a, \omega)\mu(\omega)$, for some belief $\mu$. Let $\hat a(\mu)$ be the model's
choice of an action in $a^*(\mu)$ that maximizes $\sum_\omega v(a, \omega)\mu(\omega)$ over
$a^*(\mu)$, and let $\hat v(\mu) = \sum_\omega v(\hat a(\mu), \omega)\mu(\omega)$.

A signal $\pi$ has realizations $s$ in a finite set $\operatorname{Fin}(n)$ and a law
$\pi(\cdot \mid \omega)$ for each state. With $q(s) = \sum_\omega \pi(s \mid \omega)\mu_0(\omega)$,
its posterior is $\mu_s(\omega) = \pi(s \mid \omega)\mu_0(\omega) / q(s)$ when $q(s) > 0$, and a
belief the model chooses otherwise. The value of the signal is
$\sum_s \sum_\omega \pi(s \mid \omega)\mu_0(\omega)\, v(\hat a(\mu_s), \omega)$, and the Sender
benefits from persuasion when some signal has value greater than $\hat v(\mu_0)$. A distribution
of posteriors is a probability mass function $\tau$ on beliefs with finite support; it is
Bayes-plausible when $\sum_\mu \tau(\mu)\mu(\omega) = \mu_0(\omega)$ for every state $\omega$,
where here and below $\mu$ runs over the support of $\tau$. The concave closure of $\hat v$ is
$V(\mu) = \sup\{z : (\mu, z) \in \operatorname{co}(\operatorname{graph} \hat v)\}$. Then:

1. the Sender benefits from persuasion if and only if some Bayes-plausible distribution of
   posteriors $\tau$ has $\sum_\mu \tau(\mu)\hat v(\mu) > \hat v(\mu_0)$;
2. the supremum of the values of signals is $V(\mu_0)$: it is an upper bound of these values,
   and no smaller number is; and the Sender benefits from persuasion if and only if
   $V(\mu_0) > \hat v(\mu_0)$.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6)
(2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section I.B, Corollaries 1 and 2
(pp. 2596–2597). -/
public theorem_wanted persuasion_value_concaveClosure (Ω A : Type*) [Fintype Ω] [Nonempty Ω]
    [MetricSpace A] [CompactSpace A] [Nontrivial A]
    (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (u v : A → Ω → ℝ)
    (hu : ∀ ω, Continuous (fun a ↦ u a ω))
    (hv : ∀ ω, Continuous (fun a ↦ v a ω))
    (hActions : ∀ a, ∃ μ : Belief Ω, a ∈ bestResponses Ω A u μ) :
    let P := ❰bayesianPersuasionWithSignals❱ Ω A μ₀ hμ₀ u v hu hv hActions
    (P.BenefitsFromPersuasion ↔ ∃ τ : PosteriorDistribution Ω, P.IsBayesPlausible τ ∧
        P.hatV μ₀ < ∑ μ ∈ τ.property.toFinset, posteriorMass Ω τ μ * P.hatV μ) ∧
      IsLUB (Set.range P.value) (P.concaveClosure μ₀) ∧
      (P.BenefitsFromPersuasion ↔ P.hatV μ₀ < P.concaveClosure μ₀)

end WantedExt.Economics.PersuasionConcaveClosureWanted
