# An optimal signal exists

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), $\hat v$ is upper semicontinuous, and an optimal signal exists; its value is $V(\mu_0)$.

## Proof sketch

*Upper semicontinuity.* Let $\mu_n \to \mu$. Since $u$ is continuous and $A$ is compact, the correspondence $a^*$ has a closed graph, so a subsequence of $\hat a(\mu_n)$ along which $\hat v(\mu_n)$ tends to $\limsup_n \hat v(\mu_n)$ has a further subsequence converging to some $a \in a^*(\mu)$; by continuity of $v$,

$$
\limsup_n \hat v(\mu_n) = \sum_\omega v(a, \omega)\mu(\omega) \le \hat v(\mu).
$$

*Attainment.* $\hat v$ is bounded, because $v$ is continuous on the compact $A \times \Omega$. The set $H$ of points of the hypograph of $\hat v$ with height at least $\inf \hat v$ is closed, by upper semicontinuity, and bounded, hence compact, so its convex hull is compact: by Carathéodory's theorem (Mathlib's `eq_pos_convex_span_of_mem_convexHull`, `Mathlib/Analysis/Convex/Caratheodory.lean`, line 122 at commit fc4f59e5) every point of it is a convex combination of at most $|\Omega| + 1$ points of $H$, so it is the continuous image of the compact set of such weights and points. The supremum defining $V(\mu_0)$ is the same over the convex hull of the hypograph as over that of the graph, and it is attained in the compact convex hull of $H$: $(\mu_0, V(\mu_0)) = \sum_i \gamma_i (\mu_i, z_i)$ with $z_i \le \hat v(\mu_i)$. Every $z_i$ with $\gamma_i > 0$ equals $\hat v(\mu_i)$, since raising it would put a point above $(\mu_0, V(\mu_0))$ in the convex hull of the graph.

*Existence.* The weights $\gamma_i$ on the points $\mu_i$ form a Bayes-plausible distribution with $\sum_i \gamma_i \hat v(\mu_i) = V(\mu_0)$, so by [the reduction](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md) some signal has value $V(\mu_0)$, the largest possible by [the concave closure result](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md).

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)
- [The value of persuasion is the concave closure at the prior](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section I.B, p. 2596 ("Our focus on Sender-preferred equilibria, however, implies that $\hat v$ is upper semicontinuous which in turn ensures the existence of an optimal signal"), with Corollary 2 (p. 2597) for the value. The proof above is the closed-graph and compactness argument.
