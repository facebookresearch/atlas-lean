# Lipnowski–Mathevet–Wei attention management

When an agent must pay attention costs to process information, even a principal who shares the agent's preferences over actions can strictly gain by withholding information, steering the agent's limited attention.

**Setting.** A finite state set $\Theta$, prior $\mu_0$, and a common material payoff $u(a,\theta)$. The principal offers a Bayes-plausible distribution of posteriors $\tau$. The agent then processes any garbling $\sigma$ of $\tau$ (a mean-preserving contraction), paying the posterior-separable cost $C_\phi(\sigma)$, and acts optimally. The principal maximizes expected material payoff and does not bear the attention cost. Evaluate the implementability reduction over agent best responses, choosing a material-payoff-maximizing best response when the agent is indifferent.

**Theorem (Lipnowski, Mathevet and Wei 2020).**

- Without loss, the principal offers an attention-incentive-compatible $\tau$, one that the agent processes fully:

    $$
    \tau\in\arg\max_{\sigma\preceq\tau}\Big(\int V(\mu)\,\sigma(d\mu)-C_\phi(\sigma)\Big),\qquad V(\mu)=\max_a\int u(a,\theta)\,\mu(d\theta).
    $$

- Full disclosure is in general not optimal: there are environments in which offering a strict garbling of full information strictly raises the principal's payoff.

## Expansion

- Show that offering the agent's eventual processed information yields the same outcome, giving the incentive-compatibility reduction.
- Characterize attention-incentive-compatible distributions through the concave envelope of $V-\phi$ on the support.
- Exhibit an environment where coarse but decision-relevant information induces more processing of relevant distinctions than full disclosure.

## Depends on

- [Posterior-separable information cost](../../comparisons-of-signals/experiments-and-value-of-information/posterior-separable-information-cost.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Lipnowski, E., Mathevet, L. and Wei, D. (2020). Attention Management. American Economic Review: Insights 2, 17–32](https://doi.org/10.1257/aeri.20190165)
- Follow-up by the same authors: [Lipnowski, E., Mathevet, L. and Wei, D. (2022). Optimal attention management: A tractable framework. Games and Economic Behavior](https://doi.org/10.1016/j.geb.2022.01.029)
