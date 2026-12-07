# Value of Bayesian persuasion and convexity–concavity benchmarks

In a finite-state Bayesian persuasion problem, the sender strictly benefits from persuasion if and only if $\operatorname{cav}(\hat{v})(\mu_0) > \hat{v}(\mu_0)$; concave indirect utility makes no information optimal, while convex indirect utility makes full disclosure optimal.

Let $(\Omega, \mu_0, A, u, v)$ be a [finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md) with indirect utility $\hat{v}$ and [concave closure](concave-closure-of-sender-indirect-utility.md) $\operatorname{cav}(\hat{v})$.

**Theorem (Kamenica–Gentzkow 2011, Corollary 2 and Sections II–III).**

1. **Strict benefit of persuasion:** The sender strictly improves upon an uninformative signal ($\tau = \delta_{\mu_0}$) if and only if $\operatorname{cav}(\hat{v})(\mu_0) > \hat{v}(\mu_0)$.
2. **Concave benchmark (no disclosure):** If $\hat{v}$ is concave on $\Delta(\Omega)$, then $\operatorname{cav}(\hat{v}) = \hat{v}$ everywhere, and an uninformative signal is optimal for every prior $\mu_0$.
3. **Convex benchmark (full disclosure):** If $\hat{v}$ is convex on $\Delta(\Omega)$, then full disclosure ($\tau = \sum_\omega \mu_0(\omega)\delta_{\delta_\omega}$) attains

    $$
    \operatorname{cav}(\hat{v})(\mu_0) = \sum_{\omega \in \Omega} \mu_0(\omega) \hat{v}(\delta_\omega)
    $$

    and is optimal for every prior $\mu_0$.

**Proof sketch.** Part 1 is immediate from the [concavification theorem](kamenica-gentzkow-concavification-theorem.md). Part 2 follows from finite Jensen's inequality on the simplex $\Delta(\Omega)$: for any finitely supported Bayes-plausible $\tau$, $\mathbb{E}_\tau[\hat{v}(\mu)] \le \hat{v}(\mu_0)$. Part 3 follows by applying finite Jensen's inequality to the concave function $-\hat{v}$: every $\mu \in \Delta(\Omega)$ is the convex combination $\sum_\omega \mu(\omega) \delta_\omega$, so $\hat{v}(\mu) \le \sum_\omega \mu(\omega) \hat{v}(\delta_\omega)$, whose expectation under any Bayes-plausible $\tau$ is $\sum_\omega \mu_0(\omega) \hat{v}(\delta_\omega)$, achieved by full disclosure.

## Depends on

- [Finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md)
- [Concave closure (concavification) of sender indirect utility](concave-closure-of-sender-indirect-utility.md)

## Proof depends on

- [Kamenica–Gentzkow concavification theorem for optimal Bayesian persuasion](kamenica-gentzkow-concavification-theorem.md)
- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion", *American Economic Review* 101(6):2590–2615, 2011, [doi:10.1257/aer.101.6.2590](https://doi.org/10.1257/aer.101.6.2590), Section I.B (Corollary 2, p. 2597), Section II (Remark 1, p. 2600), and Section III (p. 2602).
