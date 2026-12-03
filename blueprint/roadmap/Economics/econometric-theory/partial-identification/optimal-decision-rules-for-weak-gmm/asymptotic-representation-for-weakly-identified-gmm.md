# Asymptotic representation theorem for weakly identified GMM

In the [weakly identified GMM setting](weakly-identified-gmm-and-its-gaussian-process-experiment.md), let $\Theta \subseteq \mathbb R^p$, and for each score $f \in \mathcal T(P_0)$ let a sequence of laws $P_{n,f}$ on $\mathcal X$ satisfying the differentiability condition of that page be given, with $X_1, \dots, X_n$ independent with law $P_{n,f}$. Let $\mathcal H^\perp$ be the null space of the linear map $f \mapsto E_{P_0}[f(X)\phi(X, \cdot)]$ on $\mathcal T(P_0)$ and $\mathcal H^*$ its orthogonal complement in $\mathcal T(P_0)$ for the inner product of $L^2(P_0)$; write $f = f^* + f^\perp$ for the corresponding decomposition of a score, and

$$
\mathcal H^*_{\theta^*} = \{ f^* \in \mathcal H^* : E_{P_0}[f^*(X)\phi(X, \theta^*)] = 0 \}.
$$

*Actions and statistics.* The action set $\mathcal A$ is a metric space with its Borel $\sigma$-field, and $L : \mathcal A \times \Theta_0 \to [0, \infty)$. A statistic $S_n : \mathcal X^n \to \mathcal A$ is a measurable map, and $S_n \Rightarrow S_f$ under $P_{n,f}$ means that the law of $S_n(X_1, \dots, X_n)$ under $P_{n,f}$ converges weakly to the Borel law of $S_f$ on $\mathcal A$.

*The Gaussian process experiment.* Suppose the centered Gaussian process with covariance $\Sigma$ on the compact set $\Theta_0$ has a version with continuous paths. For $m \in \mathcal H$, which is continuous on $\Theta_0$, let $g$ be a Gaussian process with mean $m$ and covariance $\Sigma$, realized as a random element of the space $C(\Theta_0, \mathbb R^k)$ of continuous functions with the supremum norm, and let $E_m$ denote expectation under this law. A *randomized statistic* is $S = s(g, U)$ for a Borel map $s : C(\Theta_0, \mathbb R^k) \times [0, 1] \to \mathcal A$ and $U$ uniform on $[0, 1]$ and independent of $g$.

**Theorem.** Let $S_n$ be statistics with $S_n \Rightarrow S_f$ under $P_{n,f}$ for every $f \in \mathcal T(P_0)$. Suppose there is a subset $\mathcal S_0 \subseteq \mathcal A$ that is complete and separable for the metric of $\mathcal A$ with $\Pr\{S_f \in \mathcal S_0\} = 1$ for all $f$, and that $L(\cdot, \theta)$ is continuous for every $\theta \in \Theta_0$. Then for every $f^\perp \in \mathcal H^\perp$ there is a randomized statistic $S$ such that, with $f = f^* + f^\perp$ and $m(\cdot) = E_{P_0}[f(X)\phi(X, \cdot)]$,

$$
\liminf_{n \to \infty} E_{P_{n,f}}\bigl[L(S_n, \theta^*)\bigr] \ge E_m\bigl[L(S, \theta^*)\bigr] \qquad \text{for all } \theta^* \in \Theta_0,\ f^* \in \mathcal H^*_{\theta^*}.
$$

This page states the source's Theorem 1 with the action space, the loss, the law of $g$ and the class of randomized statistics made explicit, and with the existence of a continuous version of the Gaussian process taken as a hypothesis.

## Depends on

- [Weakly identified GMM and its Gaussian process experiment](weakly-identified-gmm-and-its-gaussian-process-experiment.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- I. Andrews and A. Mikusheva, "Optimal decision rules for weak GMM", *Econometrica* 90(2):715–748, 2022, <https://doi.org/10.3982/ECTA18678>: Section 2, condition (2), Definitions 1 and 2, footnotes 7 and 9, Theorem 1; Appendix A, Lemma 2 and the proof of Theorem 1.
