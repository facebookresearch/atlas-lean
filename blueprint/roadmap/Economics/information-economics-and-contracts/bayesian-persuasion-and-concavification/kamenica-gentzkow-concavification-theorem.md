# Kamenica–Gentzkow concavification theorem for optimal Bayesian persuasion

In a finite-state Bayesian persuasion problem, the sender's maximum achievable expected payoff across all signal experiments equals the concave closure $\operatorname{cav}(\hat{v})(\mu_0)$ evaluated at the prior, and when $A$ is finite it is attained by a straightforward signal using at most $|A|$ realizations.

Let $(\Omega, \mu_0, A, u, v)$ be a [finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md) with finite state space $\Omega$, interior prior $\mu_0 \in \Delta(\Omega)$, upper-semicontinuous indirect utility $\hat{v} : \Delta(\Omega) \to \mathbb{R}$, and [concave closure](concave-closure-of-sender-indirect-utility.md) $\operatorname{cav}(\hat{v})$.

**Theorem (Kamenica–Gentzkow 2011, Corollary 2 and Proposition 1).**

1. **Concavification value:** The supremum of the sender's expected payoff over all signal experiments $\pi$ equals $\operatorname{cav}(\hat{v})(\mu_0)$ and is attained by an optimal signal experiment $\pi^*$:

    $$
    \max_{\pi} \mathbb{E}_\pi\bigl[\hat{v}(\mu)\bigr] = \max_{\tau \in \Delta(\Delta(\Omega)) :\, \mathbb{E}_\tau[\mu] = \mu_0} \mathbb{E}_\tau\bigl[\hat{v}(\mu)\bigr] = \operatorname{cav}(\hat{v})(\mu_0).
    $$

2. **Straightforward signal bound:** When the action space $A$ is finite, there exists an optimal **straightforward** signal experiment whose realizations are action recommendations ($S \subseteq A$), using at most $|A|$ signal realizations.

This generalizes binary-state persuasion to arbitrary finite state spaces and compact action spaces.

## Depends on

- [Finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md)
- [Bayes plausibility characterization of inducible posterior distributions](bayes-plausibility-of-posterior-distributions.md)
- [Concave closure (concavification) of sender indirect utility](concave-closure-of-sender-indirect-utility.md)

## Proof depends on

- [Bayes plausibility characterization of inducible posterior distributions](bayes-plausibility-of-posterior-distributions.md)
- [Concave closure (concavification) of sender indirect utility](concave-closure-of-sender-indirect-utility.md)

## Expansion

Decomposing Kamenica and Gentzkow's concavification theorem into self-contained steps requires:

- **Upper semicontinuity and attainment:** proving from Berge's maximum theorem that $\hat{v}$ is upper semicontinuous on compact $\Delta(\Omega)$, so its truncated hypograph is compact and its convex hull is compact (by Carathéodory's theorem), ensuring $\operatorname{cav}(\hat{v})(\mu_0)$ is attained by a finitely supported Bayes-plausible posterior distribution $\tau^*$.
- **Straightforward-signal reduction ($|S| \le |A|$):** proving that conditioning on recommended actions merges all posteriors inducing the same $\hat{a}(\mu)$ into a single posterior without altering receiver optimality or sender expected utility.

## Sources

- Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion", *American Economic Review* 101(6):2590–2615, 2011, [doi:10.1257/aer.101.6.2590](https://doi.org/10.1257/aer.101.6.2590), Section I.B (Proposition 1(ii), p. 2595; existence remark, p. 2596; Corollary 2, p. 2597) and Section V (footnote 19, p. 2607).
