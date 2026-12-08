# Integral monotonicity characterizes implementable allocation rules in Markov environments

Consider a [regular Markov environment](markov-dynamic-environment.md). An allocation rule $\chi$ is *PBE-implementable* if some transfer rule $\psi$ makes $\langle\chi,\psi\rangle$ [perfect Bayesian incentive compatible](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md), and *strongly* PBE-implementable if some $\psi$ gives the direct mechanism a perfect Bayesian equilibrium in which every agent reports truthfully at every history. For $\hat\theta_{it} \in \Theta_{it}$, let $\chi \circ \hat\theta_{it}$ be the allocation rule obtained from $\chi$ by replacing $\theta_{it}$ with $\hat\theta_{it}$, and let $D^{\chi,\Gamma}_{it}$ be as in [transfers built from the dynamic envelope formula](payment-construction-satisfies-the-dynamic-envelope-condition.md).

In a regular Markov environment, an allocation rule $\chi$ is PBE-implementable if and only if there is a belief system $\Gamma \in \Gamma(\chi)$ (Conditions B(i)–B(ii) and Bayes' rule on positive-probability events) such that, for every agent $i$, period $t \ge 0$, history $\theta^{t-1}$ and types $\theta_{it}, \hat\theta_{it} \in \Theta_{it}$,

$$\int_{\hat\theta_{it}}^{\theta_{it}} \Big[D^{\chi,\Gamma}_{it}(\theta^{t-1}, r) - D^{\chi\circ\hat\theta_{it},\Gamma}_{it}(\theta^{t-1}, r)\Big]\,dr \ge 0 \qquad \text{(integral monotonicity)}.$$

When this holds, $\chi$ is strongly PBE-implementable with the transfers of that page.

## Proof sketch

The steps follow the Appendix, proof of Theorem 3 (pp. 645–648). For agent $i$, period $t$ and a period-$t$ history, let $\Phi_i(\theta_{it}, \hat\theta_{it})$ be agent $i$'s expected payoff from reporting $\hat\theta_{it}$ and reporting truthfully afterwards, which is

$$
V^{\langle\chi\circ\hat\theta_{it}, \psi\circ\hat\theta_{it}\rangle,\Gamma}_{it}(\theta^{t-1}, \theta_{it})
$$

, and let $\bar\Phi_i(\theta_{it}) = \Phi_i(\theta_{it}, \theta_{it})$. In a Markov environment $\Phi_i$ depends on agent $i$'s past reports but not on his past true types.

*Necessity.* If $\langle\chi,\psi\rangle$ with $\Gamma$ is perfect Bayesian incentive compatible, it satisfies the dynamic envelope condition, so $\bar\Phi_i$ is Lipschitz with derivative $D^{\chi,\Gamma}_{it}$ almost everywhere. By the [one-period-lie lemma](a-one-period-lie-preserves-the-dynamic-envelope-condition-in-markov-environments.md), each $\Phi_i(\cdot, \hat\theta_{it})$ is Lipschitz with derivative $D^{\chi\circ\hat\theta_{it},\Gamma}_{it}$ almost everywhere. Truthful reporting is optimal, so the [integral-monotonicity lemma](integral-monotonicity-characterizes-optimality-of-truthful-reports.md) gives integral monotonicity.

*Sufficiency.* Define $\psi$ by the envelope transfers. They satisfy the dynamic envelope condition, so the same two facts hold, and with integral monotonicity the lemma shows that a one-period deviation from truthful reporting is unprofitable at every history (in a Markov environment, at histories after past lies as well). The [one-stage-deviation principle for these transfers](one-stage-deviation-principle-for-the-envelope-transfers.md) then rules out all deviations, so truthful reporting at every history is a perfect Bayesian equilibrium.

## Depends on

- [Markov dynamic environment](markov-dynamic-environment.md)
- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)
- [Transfers built from the dynamic envelope formula satisfy it](payment-construction-satisfies-the-dynamic-envelope-condition.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Perfect Bayesian incentive compatibility implies the dynamic envelope condition](perfect-bayesian-incentive-compatibility-implies-the-dynamic-envelope-condition.md)
- [Transfers built from the dynamic envelope formula satisfy it](payment-construction-satisfies-the-dynamic-envelope-condition.md)
- [Integral monotonicity characterizes optimality of truthful reports](integral-monotonicity-characterizes-optimality-of-truthful-reports.md)
- [A one-period lie preserves the dynamic envelope condition in Markov environments](a-one-period-lie-preserves-the-dynamic-envelope-condition-in-markov-environments.md)
- [One-stage-deviation principle for the envelope transfers](one-stage-deviation-principle-for-the-envelope-transfers.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.3, Definition 5, the definitions of PBE- and strong PBE-implementability and of $\chi \circ \hat\theta_{it}$, and Theorem 3 (pp. 620–621); proof in the Appendix, proof of Theorem 3, with Lemmas A.3 and A.4 (pp. 645–648).
