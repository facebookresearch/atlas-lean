# Magill-Quinzii infinite-horizon incomplete markets

Infinite-horizon economies with incomplete markets have equilibria once Ponzi schemes are excluded, either by debt constraints or by transversality conditions, and the two exclusions give the same equilibria.

**Setting.** An infinite event tree in which each node has finitely many successors, one good at each node, households with endowments bounded above and away from zero, and additively separable, uniformly impatient, strictly concave, strictly increasing utilities. Real securities pay bounded dividends. A debt constraint bounds the value of each household's portfolio below at every node by a multiple of the present value of its future endowment; a transversality constraint requires the present value of portfolio holdings to vanish asymptotically.

**Theorem (Magill and Quinzii 1994).** (i) An equilibrium with debt constraints exists. (ii) Equilibria with debt constraints and equilibria with transversality constraints have the same allocations and prices; in particular,

$$
\lim_{T\to\infty}\sum_{\xi\in\mathbb{D}_T}\pi(\xi)\,q(\xi)\cdot\theta^h(\xi)=0\qquad\text{for every }h
$$

at any such equilibrium, where $\mathbb{D}_T$ are the date-$T$ nodes and $\pi$ supporting state prices.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove existence for truncated economies with $T$ periods, with debt bounds uniform in $T$.
- Use uniform impatience and bounded endowments to get uniform bounds on prices and portfolios, and extract a limit along $T\to\infty$ by a diagonal argument.
- Show optimality in the infinite economy by comparing with truncated plans, and establish equivalence of debt and transversality constraints via present-value bounds.

## Sources

- [Magill, M. and Quinzii, M. (1994). Infinite Horizon Incomplete Markets. Econometrica 62, 853-880.](https://doi.org/10.2307/2951735)
