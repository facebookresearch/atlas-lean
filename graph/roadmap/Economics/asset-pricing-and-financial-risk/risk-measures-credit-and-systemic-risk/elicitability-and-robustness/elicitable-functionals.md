# Elicitable functionals

Let $(\mathcal{Y}, \mathcal{A})$ be a measurable space of possible observations, let $\mathcal{P}$ be a set of probability measures on it, and let $T : \mathcal{P} \to \mathbb{R}$ be a functional, also called a *property*, with image $\operatorname{im} T$. Let $A \subseteq \mathbb{R}$ be an interval with $\operatorname{im} T \subseteq A$, the set of allowed predictions.

- A *$\mathcal{P}$-scoring function* is a map $S : A \times \mathcal{Y} \to \mathbb{R}$ such that $E_{Y \sim P} S(t, Y)$ exists for every $t \in A$ and $P \in \mathcal{P}$; $S(t, y)$ is the penalty for predicting $t$ when $y$ is observed.
- $S$ is *strictly $\mathcal{P}$-consistent* for $T$ if, for every $P \in \mathcal{P}$, $T(P)$ is the unique minimizer of $t \mapsto E_{Y \sim P} S(t, Y)$.
- $S$ is *$\mathcal{P}$-order sensitive* for $T$ if, for every $P \in \mathcal{P}$ and all $t_1, t_2 \in A$ with $t_2 < t_1 \le T(P)$ or $T(P) \le t_1 < t_2$, one has $E_{Y \sim P} S(t_1, Y) < E_{Y \sim P} S(t_2, Y)$. An order-sensitive scoring function is strictly consistent.
- $T$ is *elicitable* if it has a strictly $\mathcal{P}$-consistent scoring function.
- A map $V : A \times \mathcal{Y} \to \mathbb{R}$ is a *$\mathcal{P}$-identification function* for $T$ if $V(t, \cdot)$ is $P$-integrable and $E_{Y \sim P} V(t, Y) = 0 \iff t = T(P)$, for all $P \in \mathcal{P}$ and all $t$ in the interior of $\operatorname{im} T$ outside a fixed Lebesgue-null set; it is *oriented* if moreover $E_{Y \sim P} V(t, Y) > 0 \iff t > T(P)$ for those $t$ and $P$. $T$ is *identifiable* if it has an identification function.

For example, the mean is elicited by $S(t, y) = (y - t)^2$ on distributions with finite second moment, and the $\tau$-quantile, viewed as a set-valued functional, by the pinball loss $S(t, y) = \tau (y - t)^+ + (1 - \tau)(y - t)^-$. In risk measurement $\mathcal{P}$ is a set of distributions of positions or losses and $T$ is a [distribution-based risk measure](../law-invariant-risk-measures/distribution-based-risk-measures.md) read on distributions. Elicitability makes forecasts of $T$ comparable by average realized scores, which is the basis of comparative backtesting.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): quantiles, the standard elicitable example.

## Proof depends on

- [Fermat's rule for convex functions](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md): the first-order conditions showing that the squared and the asymmetric piecewise-linear losses are strictly consistent for the mean and the quantiles.
- Quantile function of a real measure, linked under Depends on: quantiles as minimizers of the asymmetric piecewise-linear loss.
- Strict consistency of an order-sensitive scoring function needs no further prerequisite: taking $t_1 = T(P)$ in the definition of order sensitivity gives $E_{Y \sim P} S(T(P), Y) < E_{Y \sim P} S(t, Y)$ for every $t \in A$ with $t \ne T(P)$.

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, “Elicitation and identification of properties”, *Proceedings of the 27th Conference on Learning Theory*, PMLR 35 (2014), 482–526, <https://proceedings.mlr.press/v35/steinwart14.html>, Sections 2 and 3 (equations (1)–(4), Definitions 1 and 3, and the formal definitions of scoring and identification functions).
- T. Gneiting, “Making and evaluating point forecasts”, *Journal of the American Statistical Association* 106(494) (2011), 746–762, <https://doi.org/10.1198/jasa.2011.r10138>.
- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 8 (the mean and quantile examples and the role of consistent scoring functions in backtesting).
