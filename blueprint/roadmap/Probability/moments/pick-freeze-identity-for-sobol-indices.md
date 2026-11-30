# Pick-freeze identity for Sobol' indices

Let $f : [0,1]^d \to \mathbb{R}$ be square integrable, with mean $\mu$, variance $\sigma^2$ and [functional ANOVA decomposition](functional-anova-decomposition.md) $f = \sum_u f_u$, $\sigma_u^2 = \int f_u^2$ for $u \ne \emptyset$ and $\sigma_\emptyset^2 = 0$. For $u \subseteq \{1, \dots, d\}$, *Sobol' indices* are

$$\underline{\tau}_u^2 = \sum_{v \subseteq u} \sigma_v^2, \qquad \overline{\tau}_u^2 = \sum_{v \cap u \ne \emptyset} \sigma_v^2.$$

The *closed* index $\underline{\tau}_u^2$ is the variance due to main effects and interactions of variables in $u$ only; the *total* index $\overline{\tau}_u^2$ includes every interaction involving at least one variable of $u$; and $\underline{\tau}_u^2 = \sigma^2 - \overline{\tau}_{-u}^2$. For $\sigma^2 > 0$, the normalized forms $\underline{\tau}_u^2/\sigma^2$ and $\overline{\tau}_u^2/\sigma^2$ are the closed and total sensitivity indices.

For $x, z \in [0,1]^d$ let $x_u{:}z_{-u}$ be the point with coordinates $x_j$ for $j \in u$ and $z_j$ for $j \notin u$.

**Theorem** (pick-freeze identity). Let $x$ and $z$ be independent and uniformly distributed on $[0,1]^d$. Then

$$\mathbb{E}\bigl[f(x)\, f(x_u{:}z_{-u})\bigr] = \underline{\tau}_u^2 + \mu^2.$$

Consequently $\underline{\tau}_u^2 = \operatorname{Cov}\bigl(f(x), f(x_u{:}z_{-u})\bigr)$, and $\overline{\tau}_u^2 = \tfrac12\, \mathbb{E}\bigl[(f(x) - f(x_{-u}{:}z_u))^2\bigr]$, so both indices are expectations that plain Monte Carlo estimates from evaluations of $f$ at pairs of points sharing the "frozen" coordinates, without computing any ANOVA term.

**Proof.** Expand $f(x) = \sum_v f_v(x)$. If $v$ contains some $j \notin u$, integrating $f_v(x) f(x_u{:}z_{-u})$ first in $x_j$ gives $0$, since the second factor does not depend on $x_j$ and $\int_0^1 f_v\,dx_j = 0$. For $v \subseteq u$, expanding the second factor too and using orthogonality of the ANOVA terms leaves $\int f_v(x) f_v(x_u{:}z_{-u}) = \int f_v^2 = \sigma_v^2$ when $v \ne \emptyset$, and $\mu^2$ when $v = \emptyset$. Summing over $v \subseteq u$ gives the identity. Since $f(x)$ and $f(x_u{:}z_{-u})$ both have mean $\mu$, the covariance form follows; the total index follows from $\overline{\tau}_u^2 = \sigma^2 - \underline{\tau}_{-u}^2$ and the identity for $-u$.

Freezing $x_u$ at a value $c_u$ drawn uniformly costs mean square error $\mathbb{E}\bigl[(f(x) - f(x_{-u}{:}c_u))^2\bigr] = 2\overline{\tau}_u^2$ on average over $c_u$; a particular default value needs the further assumption the source notes, that $f$ is well enough behaved that unimportance in this mean-square sense suffices.

## Depends on

- [Functional ANOVA decomposition](functional-anova-decomposition.md)

## Proof depends on

- [Functional ANOVA decomposition](functional-anova-decomposition.md)
- [Iterated integrals](../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples*, Appendix A (The ANOVA decomposition of $[0,1]^d$), <https://artowen.su.domains/mc/A-anova.pdf>: §A.6 (Sobol' indices and mean dimension), the definitions of the lower and upper indices, the relation $\underline{\tau}_u^2 = \sigma^2 - \overline{\tau}_{-u}^2$, the closed and total sensitivity indices, the interpretation for freezing variables, and the pick-freeze identity (A.14) with its proof.
- A. B. Owen, Variance components and generalized Sobol' indices, *SIAM/ASA Journal on Uncertainty Quantification* 1 (2013), 19–41, preprint <https://arxiv.org/abs/1205.1774>: §2 (Background and notation: the recursive ANOVA effects, their orthogonality and $\sigma^2 = \sum_u \sigma_u^2$) and §3 (Generalized Sobol' indices).
