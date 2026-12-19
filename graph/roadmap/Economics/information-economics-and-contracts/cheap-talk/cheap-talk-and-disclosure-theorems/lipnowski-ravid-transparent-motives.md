# Lipnowski–Ravid cheap talk with transparent motives

When the sender's preferences do not depend on the state, her best cheap-talk equilibrium payoff is the quasiconcave envelope of her value function at the prior, the cheap-talk analogue of concavification.

**Setting.** A finite state set $\Theta$ with prior $\mu_0$, a compact metrizable action set $A$, continuous payoffs $u_S(a)$ and $u_R(a,\theta)$. Let $A^*(\mu)$ be the receiver's best replies at belief $\mu$ and

$$
v(\mu)=\max u_S(A^*(\mu)),
$$

an upper semicontinuous function on $\Delta(\Theta)$.

**Theorem (Lipnowski and Ravid 2020).** The sender's maximal equilibrium payoff equals $\bar v(\mu_0)$, where $\bar v$ is the smallest quasiconcave upper semicontinuous function above $v$; equivalently

$$
\bar v(\mu_0)=\max\Big\{\min_{\mu\in\mathrm{supp}\,p}v(\mu):\ p\in\Delta(\Delta(\Theta))\text{ finitely supported},\ \int\mu\,dp=\mu_0\Big\}.
$$

## Expansion

- Equilibria correspond to Bayes-plausible belief distributions on whose support the sender is indifferent, using receiver mixing to equalize payoffs.
- A common payoff $s$ can be implemented by a given finitely supported Bayes-plausible distribution only when $s$ belongs, at every used belief, to the interval of sender payoffs attainable by mixing among receiver best replies.
- Use the quasiconcave-envelope construction to find a Bayes-plausible distribution for which this common-payoff condition holds at the maximal equilibrium payoff; do not infer that all lower payoffs are implementable.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)
- [The value of persuasion is the concave closure at the prior](../../bayesian-persuasion/the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Lipnowski, E. and Ravid, D. (2020). Cheap Talk With Transparent Motives. Econometrica 88, 1631–1660](https://doi.org/10.3982/ecta15674)
