# Data-driven Wasserstein DRO: finite-sample guarantees and tractable reformulations

Wasserstein balls around the empirical distribution with suitably shrinking radii contain the true light-tailed distribution with high probability, giving finite-sample certificates, almost-sure convergence of the optimal value and tractable convex reformulations.

**Theorem (data-driven Wasserstein DRO).** Let $\mathbb{P}$ be a distribution on $\Xi \subseteq \mathbb{R}^m$ with $m \ne 2$ that is light-tailed: $A = \mathbb{E}_{\mathbb{P}} \exp(\|\xi\|^a) < \infty$ for some $a > 1$. Let $\widehat{\mathbb{P}}_N$ be the empirical distribution of $N$ i.i.d. samples, $\mathbb{B}_\varepsilon(\widehat{\mathbb{P}}_N)$ the Wasserstein-1 ball of radius $\varepsilon$, $\mathbb{X}$ a set of decisions and $h(x, \xi)$ a loss, and let $\widehat J_N$ and $\widehat x_N$ be the optimal value and an optimizer of

$$
\inf_{x \in \mathbb{X}} \ \sup_{\mathbb{Q} \in \mathbb{B}_{\varepsilon_N}(\widehat{\mathbb{P}}_N)} \mathbb{E}_{\mathbb{Q}} \bigl[ h(x, \xi) \bigr], \qquad J^\star = \inf_{x \in \mathbb{X}} \mathbb{E}_{\mathbb{P}} h(x, \xi) .
$$

1. (Finite-sample guarantee.) There are $c_1, c_2 > 0$ depending only on $a$, $A$ and $m$ such that for all $N \ge 1$ and $\varepsilon > 0$, $\mathbb{P}^N\bigl( W(\mathbb{P}, \widehat{\mathbb{P}}_N) \ge \varepsilon \bigr) \le c_1 e^{-c_2 N \varepsilon^{\max\{m, 2\}}}$ if $\varepsilon \le 1$ and $\le c_1 e^{-c_2 N \varepsilon^{a}}$ if $\varepsilon > 1$. For $\beta \in (0, 1)$ let

$$
\varepsilon_N(\beta) = \begin{cases} \bigl( \log(c_1/\beta) / (c_2 N) \bigr)^{1/\max\{m, 2\}} & \text{if } N \ge \log(c_1/\beta)/c_2, \\ \bigl( \log(c_1/\beta) / (c_2 N) \bigr)^{1/a} & \text{otherwise}. \end{cases}
$$

With $\varepsilon_N = \varepsilon_N(\beta)$, $\mathbb{P}^N\bigl( \mathbb{E}_{\mathbb{P}} h(\widehat x_N, \xi) \le \widehat J_N \bigr) \ge 1 - \beta$.
2. (Asymptotic consistency.) Let $\beta_N \in (0, 1)$ with $\sum_N \beta_N < \infty$ and $\varepsilon_N = \varepsilon_N(\beta_N) \to 0$. If $h(x, \cdot)$ is upper semicontinuous and $|h(x, \xi)| \le L(1 + \|\xi\|)$ for all $x \in \mathbb{X}$ and $\xi \in \Xi$, then $\mathbb{P}^\infty$-almost surely $\widehat J_N \to J^\star$, and $\widehat J_N \ge J^\star$ for all sufficiently large $N$. If in addition $\mathbb{X}$ is closed and $h(\cdot, \xi)$ is lower semicontinuous for every $\xi$, every accumulation point of $(\widehat x_N)$ is almost surely optimal for $J^\star$.
3. (Tractable reformulation.) If $\Xi$ is closed and convex and $h(x, \xi) = \max_{k \le K} \ell_k(\xi)$ for fixed $x$, where each $-\ell_k$ is proper, convex and lower semicontinuous and $\ell_k \not\equiv -\infty$ on $\Xi$, then for every $\varepsilon \ge 0$ the worst-case expectation over $\mathbb{B}_\varepsilon(\widehat{\mathbb{P}}_N)$ equals the optimal value of a finite convex program in the conjugates of the $-\ell_k$ and the support function of $\Xi$, with a number of variables and constraints polynomial in $N$ and $K$.

The sequence $\widehat J_N$ need not be monotone: for $h(x, \xi) = \xi$ on $\Xi = \mathbb{R}$ the robust value is the sample mean plus $\varepsilon_N$, which can increase by order $1/N$ from one $N$ to the next while $\varepsilon_N$ decreases by $o(1/N)$, so item 2 asserts convergence together with the eventual bound $\widehat J_N \ge J^\star$, not monotonicity.

## Expansion

Part 1 combines the measure-concentration theorem for empirical Wasserstein distances of light-tailed laws with the containment $\mathbb{P} \in \mathbb{B}_{\varepsilon_N}(\widehat{\mathbb{P}}_N)$, which gives $\mathbb{E}_{\mathbb{P}} h(\widehat x_N, \xi) \le \widehat J_N$. Part 2 uses Borel–Cantelli to obtain containment for all large $N$, hence $\widehat J_N \ge J^\star$, and the linear growth with upper semicontinuity to show that worst-case distributions in shrinking balls cannot raise the expected loss in the limit. Part 3 applies Wasserstein duality to rewrite the worst case as a minimization over the multiplier and dualizes each inner supremum of a concave piece by Fenchel conjugation. Pages needed: measure concentration of empirical Wasserstein distances, the containment argument, Borel–Cantelli, Wasserstein duality, and Fenchel conjugation of concave pieces.

## Depends on

- [Strong duality for Wasserstein distributionally robust optimization](strong-duality-for-wasserstein-dro.md)

## Proof depends on

- [Strong duality for Wasserstein distributionally robust optimization](strong-duality-for-wasserstein-dro.md)

## Sources

- P. Mohajerin Esfahani and D. Kuhn, *Data-driven distributionally robust optimization using the Wasserstein metric: performance guarantees and tractable reformulations*, Mathematical Programming 171, 115-166, 2018, Theorems 3.4, 3.5, 3.6 and 4.2, with numbering as in arXiv:1505.05116v3. <https://doi.org/10.1007/s10107-017-1172-1>
