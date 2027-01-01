# f3 with a heterozygote ascertained on a tree with three populations

Let $A, B, C$ be the leaves of a rooted tree, and let $X$ be the node at which the three paths between the leaves meet. The allele frequency follows the neutral [Wright–Fisher diffusion](../../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md) along the edges, independently on different edges given the frequencies at their upper ends. A path of diffusion length $\tau$ has the *retention factor* $e^{-\tau}$. The most recent common ancestor $M$ of the three populations lies on the path from $X$ to one of the leaves, possibly at $X$. Let $u$ be the retention factor of the path between $M$ and $X$, and let $\alpha, \beta, \gamma$ be those of the paths to $A, B, C$ that begin at $X$, or at $M$ for the leaf on whose side $M$ lies. Let $a, b, c$ be the frequencies in $A, B, C$.

1. Let $M$ have the frequency $r$. For $Y \in \{A, C\}$ with the frequency $y \in \{a, c\}$

    $$
    \mathbb E_r\bigl[(c - a)(c - b)\, y(1 - y)\bigr] = r(1 - r)\bigl(P_Y + Q_Y\, (1 - 5r + 5r^2)\bigr)
    $$

    with the following numbers, which do not depend on $\beta$.

    | $M$ on the side of | $5 P_A / (\alpha u)$ | $5 Q_A / (\alpha u)$ |
    |---|---|---|
    | $A$ | $1 - \gamma$ | $-(1 - \gamma)$ |
    | $B$ | $\frac14 (1 - \alpha^2)(1 - u^2) + 1 - \gamma$ | $-(1 - \alpha^2)(u^2 - u^5) - (1 - \gamma) u^5$ |
    | $C$ | $\frac14 (1 + \alpha^2)(1 - u^2) + 1 - \gamma$ | $1 - u^2 - \alpha^2 (u^2 - u^5) - (1 - \gamma)$ |

    | $M$ on the side of | $5 P_C / \gamma$ | $5 Q_C / \gamma$ |
    |---|---|---|
    | $A$ or $B$ | $\frac14 u (1 + u^2)(1 - \gamma^2)$ | $u^3 (1 - \gamma^2) - u^6 (\gamma^2 - \gamma^5)$ |
    | $C$ | $\frac12 (1 - \gamma^2) + 1 - u$ | $u - 2\gamma^2 + \gamma^5$ |

    If the frequency $r$ is taken at an ancestor of $M$ instead, and $s$ is the retention factor of the path from it to $M$, then $P_Y$ is replaced by $s P_Y$ and $Q_Y$ by $s^6 Q_Y$.
2. Weight the frequency $r$ of $M$ with the measure $dr / r$ on $(0, 1)$. Let $\varrho_Y$ be the retention factor of the path from $M$ to $Y$. Then

    $$
    \frac{\int_0^1 \mathbb E_r\bigl[(c - a)(c - b)\, y(1 - y)\bigr]\, \frac{dr}r}{\int_0^1 \mathbb E_r\bigl[y(1 - y)\bigr]\, \frac{dr}r} = \frac{P_Y + \frac16 Q_Y}{\varrho_Y} .
    $$

The formulas for a heterozygote ascertained in $B$ follow from those for $A$ by exchanging $A$ and $B$.

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Martingale problem for the Wright–Fisher diffusion](../../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)

## Proof depends on

- [Decay of heterozygosity](../../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-heterozygosity.md)
- [Gegenbauer eigenfunctions of the neutral generator without mutation](../../../population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/gegenbauer-eigenfunctions-without-mutation.md), whose first three functions are multiples of $x(1 - x)$, $x(1 - x)(1 - 2x)$ and $x(1 - x)(1 - 5x + 5x^2)$, with the eigenvalues $-1, -3, -6$

## Expansion

First compare the second item with the closed forms in Appendix C of the cited paper. A good expansion writes the products of $x$ and $x^2$ with the first two [eigenfunctions of the neutral generator](../../../population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/gegenbauer-eigenfunctions-without-mutation.md) as combinations of the first three. The five cases are then short calculations.

## Related topics

- [Heterozygote ascertainment keeps f3 of an unadmixed target nonnegative](heterozygote-ascertained-f3-positivity-patterson.md)

## Sources

- N. Patterson et al., "Ancient admixture in human history", Genetics 192 (2012), 1065–1093, <https://doi.org/10.1534/genetics.112.145037>, Appendix C, Theorem 1 and equations (A1)–(A3), for the statistic and for integrals of this kind in closed form (not read; unverified). The formulas given here and their proof are derived here.
