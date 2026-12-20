# Elicitable functionals

Let $(\mathcal{Y}, \mathcal{A})$ be a measurable space of possible observations, let $\mathcal{P}$ be a set of probability measures on it, and let $T : \mathcal{P} \to \mathbb{R}$ be a functional, also called a *property*, with image $\operatorname{im} T$. Let $A \subseteq \mathbb{R}$ be an interval with $\operatorname{im} T \subseteq A$, the set of allowed predictions.

- A *$\mathcal{P}$-scoring function* is a map $S : A \times \mathcal{Y} \to \mathbb{R}$ such that, for each $t \in A$, the map $y \mapsto S(t, y)$ is measurable and, for every $P \in \mathcal{P}$, at least one of the integrals of its positive and negative parts is finite. The expected score $E_{Y \sim P} S(t, Y)$ is their difference in the extended reals; it may be infinite, but is never an undefined difference of two infinities. $S(t, y)$ is the penalty for predicting $t$ when $y$ is observed.
- $S$ is *strictly $\mathcal{P}$-consistent* for $T$ if, for every $P \in \mathcal{P}$, $T(P)$ is the unique minimizer of $t \mapsto E_{Y \sim P} S(t, Y)$. For a set-valued target $\Gamma$, which assigns to each $P \in \mathcal{P}$ a nonempty set $\Gamma(P) \subseteq A$, $S$ is *strictly $\mathcal{P}$-consistent* for $\Gamma$ if, for every $P \in \mathcal{P}$, $\Gamma(P)$ equals the set of minimizers of $t \mapsto E_{Y \sim P} S(t, Y)$.
- $S$ is *$\mathcal{P}$-order sensitive* for $T$ if, for every $P \in \mathcal{P}$ and all $t_1, t_2 \in A$ with $t_2 < t_1 \le T(P)$ or $T(P) \le t_1 < t_2$, one has $E_{Y \sim P} S(t_1, Y) < E_{Y \sim P} S(t_2, Y)$. An order-sensitive scoring function is strictly consistent.
- $T$ is *elicitable* if it has a strictly $\mathcal{P}$-consistent scoring function.
- A map $V : A \times \mathcal{Y} \to \mathbb{R}$ is a *$\mathcal{P}$-identification function* for $T$ if $V(t, \cdot)$ is $P$-integrable and $E_{Y \sim P} V(t, Y) = 0 \iff t = T(P)$, for all $P \in \mathcal{P}$ and all $t$ in the interior of $\operatorname{im} T$ outside a fixed Lebesgue-null set; it is *oriented* if moreover $E_{Y \sim P} V(t, Y) > 0 \iff t > T(P)$ for those $t$ and $P$. $T$ is *identifiable* if it has an identification function.

For example, fix $\tau \in (0, 1)$. The *pinball score* at level $\tau$ is $S_\tau(t, y) = \tau (y - t)^+ + (1 - \tau)(y - t)^-$ for $t, y \in \mathbb{R}$. For a probability measure $P$ on $\mathbb{R}$, the set of *$\tau$-quantiles* of $P$ is $\{t \in \mathbb{R} : P((-\infty, t)) \le \tau \le P((-\infty, t])\}$; it contains $Q_P(\tau)$, the value at $\tau$ of the quantile function of $P$. Write $\mathcal{P}_1$ for the class of probability measures on $\mathbb{R}$ with finite first moment. In risk measurement $\mathcal{P}$ is a set of distributions of positions or losses and $T$ is a [distribution-based risk measure](../law-invariant-risk-measures/distribution-based-risk-measures.md) read on distributions. Elicitability makes forecasts of $T$ comparable by average realized scores, which is the basis of comparative backtesting.

## Remarks

- For a criterion for minimizing a convex expected score, see [Fermat's rule for convex functions](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md).

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): quantiles, the standard elicitable example.

## Proof depends on

None.

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, “Elicitation and identification of properties”, *Proceedings of the 27th Conference on Learning Theory*, PMLR 35 (2014), 482–526, <https://proceedings.mlr.press/v35/steinwart14.html>, Sections 2 and 3 (equations (1)–(4), Definitions 1 and 3, and the formal definitions of scoring and identification functions; Section 3, p. 6, notes that a nonnegative measurable loss always has an expected score, which may be infinite).
- T. Gneiting, “Making and evaluating point forecasts”, *Journal of the American Statistical Association* 106(494) (2011), 746–762, <https://doi.org/10.1198/jasa.2011.r10138>; read as arXiv:0912.0902v2: Definition 2.1 (consistency for a set-valued functional), Section 3.3 (the definition of an α-quantile, the asymmetric piecewise linear scoring function (24), and Theorem 3.3(c) with $g(x) = x$, which makes it strictly consistent for the α-quantile on the probability measures with finite first moment).
- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 8 (the mean and quantile examples and the role of consistent scoring functions in backtesting).
