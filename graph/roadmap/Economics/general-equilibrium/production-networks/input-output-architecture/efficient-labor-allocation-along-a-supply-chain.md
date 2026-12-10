# Efficient labor allocation along a supply chain

Let $\alpha \in (0, 1)$, let $z_0, z_1, \dots > 0$ satisfy $\sum_n\alpha^n|\log z_n| < \infty$, and let $l > 0$. For labor allocations $(l_n)_{n \ge 0}$ with $l_n > 0$ and $\sum_nl_n \le l$, let

$$c\bigl((l_n)\bigr) = \prod_{n=0}^\infty\Bigl(\frac{z_n\,l_n^{1-\alpha}}{\alpha^{\alpha}(1-\alpha)^{1-\alpha}}\Bigr)^{\alpha^n} \in [0, \infty),$$

the infinite product being understood through the series of logarithms, which converges or diverges to $-\infty$.

**Theorem.** The maximum of $c$ over such allocations is $l\prod_{n=0}^\infty z_n^{\alpha^n}$.

In the source (page 570), this is the planner's problem for a single supply chain, which the source uses to show that every countably stable equilibrium is efficient.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 2.4, the discussion of efficiency after Proposition 1. Page 570.
