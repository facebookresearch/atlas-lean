# Bayes plausibility characterization of inducible posterior distributions

A finitely supported distribution over posterior beliefs can be induced by a signal experiment from prior $\mu_0$ if and only if its expected posterior equals the prior $\mu_0$.

Let $(\Omega, \mu_0, A, u, v)$ be a [finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md) with finite state space $\Omega$ and interior prior $\mu_0 \in \Delta(\Omega)$. A Borel probability distribution $\tau \in \Delta(\Delta(\Omega))$ is **Bayes-plausible** if its barycenter equals the prior:

$$
\mathbb{E}_\tau[\mu] = \int_{\Delta(\Omega)} \mu\, d\tau(\mu) = \mu_0.
$$

**Theorem (Kamenica–Gentzkow 2011, Section I.B, Proposition 1).** For a finitely supported distribution $\tau = \sum_{s \in S} \tau_s \delta_{\mu_s}$ on $\Delta(\Omega)$ (with $\tau_s > 0$, $\sum_{s \in S} \tau_s = 1$, and $\mu_s \in \Delta(\Omega)$):

1. Every signal experiment $\pi : \Omega \to \Delta(S)$ induces a Bayes-plausible distribution of posteriors $\tau$ via $\tau_s = \sum_{\omega} \mu_0(\omega) \pi(s \mid \omega)$ and Bayes' rule $\mu_s(\omega) = \mu_0(\omega) \pi(s \mid \omega) / \tau_s$ whenever $\tau_s > 0$.
2. Conversely, if $\tau$ is Bayes-plausible (and $\mu_0(\omega) > 0$ for all $\omega \in \Omega$), then the signal experiment

    $$
    \pi(s \mid \omega) = \frac{\tau_s \mu_s(\omega)}{\mu_0(\omega)}, \qquad s \in S, \; \omega \in \Omega,
    $$

    is well-defined, satisfies $\sum_{s \in S} \pi(s \mid \omega) = 1$, and induces the exact posterior distribution $\tau$.

**Proof sketch.** Necessity is the law of iterated expectations, summing $\tau_s \mu_s(\omega) = \mu_0(\omega)\pi(s \mid \omega)$ over $s$ to recover $\mu_0(\omega)$. For sufficiency, $\mu_0(\omega) > 0$ ensures $\pi(s \mid \omega) \ge 0$ is well-defined; Bayes plausibility gives $\sum_s \pi(s \mid \omega) = 1$, marginalizing over $\omega$ gives $\sum_\omega \mu_0(\omega)\pi(s \mid \omega) = \tau_s$, and Bayes' rule recovers $\mu_s$.

## Depends on

- [Finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md)

## Proof depends on

- [Finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md)

## Sources

- Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion", *American Economic Review* 101(6):2590–2615, 2011, [doi:10.1257/aer.101.6.2590](https://doi.org/10.1257/aer.101.6.2590), Section I.B, Proposition 1 (p. 2595) and Appendix A (p. 2610).
