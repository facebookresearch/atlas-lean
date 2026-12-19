# Dynamic information policy

A dynamic information policy is a commitment to a history-dependent sequence of signals about a possibly evolving state; it induces a belief process for the receiver whose law is the object of dynamic information design.

**Setting.** Discrete time $t=0,1,2,\dots$, a finite state space $\Omega$, and a state process $(\omega_t)$ that is a Markov chain with transition matrix $P$ and initial law $\mu_0$; the fixed-state case is $P=I$.

**Definition (dynamic information policy).** A policy is a sequence of kernels $\pi_t(\cdot\mid\omega_0,\dots,\omega_t,s_0,\dots,s_{t-1})$ on a realization space $S$. The induced belief process is

$$
\mu_t(\omega)=\Pr(\omega_t=\omega\mid s_0,\dots,s_t),\qquad \omega\in\Omega,
$$

written as a row vector, with filtration $\mathcal F_t=\sigma(s_0,\dots,s_t)$.

**Conventions.** Every induced belief process satisfies the prediction-splitting identity

$$
\mathbb E[\mu_{t+1}\mid\mathcal F_t]=\mu_tP,
$$

so with a fixed state it is a martingale. Policies may also be defined in continuous time; the receiver's actions at $t$ are measurable with respect to $\mathcal F_t$.

## Depends on

- [Bayesian persuasion with signals](../../bayesian-persuasion/bayesian-persuasion-with-signals.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Ely, J. (2017). Beeps. American Economic Review 107, 31–53](https://doi.org/10.1257/aer.20150218)
- [Renault, J., Solan, E. and Vieille, N. (2017). Optimal dynamic information provision. Games and Economic Behavior 104, 329–349](https://doi.org/10.1016/j.geb.2017.04.010)
- Static background: [Gentzkow, M. and Kamenica, E. (2016). A Rothschild-Stiglitz Approach to Bayesian Persuasion. American Economic Review 106, 597–601](https://doi.org/10.1257/aer.p20161049)
