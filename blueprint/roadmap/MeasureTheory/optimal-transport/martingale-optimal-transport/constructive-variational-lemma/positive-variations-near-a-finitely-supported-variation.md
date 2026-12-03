# Positive variations near a finitely supported positive variation

Let $c$ be continuous and $\sigma$ a finitely supported positive [variation](variations-of-martingale-transport-plans.md) with

$$\operatorname{spt}|\sigma| \subseteq \{x_1, \dots, x_n\} \times \{y_1, \dots, y_m\},$$

 and for $\varepsilon > 0$ let

$$R_{ij}(\varepsilon) = [x_i - \varepsilon, x_i + \varepsilon] \times [y_j - \varepsilon, y_j + \varepsilon].$$

Then there is $\varepsilon > 0$ such that the rectangles $R_{ij}(\varepsilon)$ are disjoint and every variation $\sigma'$ with $|\sigma'|$ concentrated on $\bigcup_{i,j} R_{ij}(\varepsilon)$ and $|\sigma - \sigma'|(R_{ij}(\varepsilon)) \le \varepsilon$ for all $i, j$ is positive.

## Depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Expansion

The proof relies on the continuity of $c$. Writing $\int c\,d\sigma' = \sum_{i,j} \int_{R_{ij}} c\,d\sigma'$ and comparing with $\sum c(x_i, y_j) \sigma(\{(x_i, y_j)\})$, a proof must establish a bound on the total variation $|\sigma'|(R_{ij}(\varepsilon))$ in terms of the oscillation of $c$ on the rectangles; this needs more than the condition on $|\sigma - \sigma'|(R_{ij})$ alone, so the estimate must be stated with the bound it uses. Until these are in place, this page is not ready.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, Lemma B.5.
