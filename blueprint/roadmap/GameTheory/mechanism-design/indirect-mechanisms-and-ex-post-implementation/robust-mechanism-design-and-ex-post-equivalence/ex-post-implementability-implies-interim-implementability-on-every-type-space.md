# Ex post implementability implies interim implementability on every type space

In a [payoff environment](payoff-environments-and-social-choice-correspondences.md), if a social choice correspondence $F$ is [ex post implementable](interim-and-ex-post-implementability.md), then $F$ is interim implementable on every [type space](type-spaces-with-known-payoff-types.md).

## Proof sketch

If $f^*$ is ex post incentive compatible and selects from $F$, the direct mechanism $f(t) = f^*(\hat\theta(t))$ on any type space achieves $F$. A type $t_i$ that reports $t'_i$ obtains the outcome $f^*(\hat\theta_i(t'_i), \theta_{-i})$ against payoff types $\theta_{-i}$ of the others; truth-telling is a best report against every $\theta_{-i}$, hence against every belief over them.

## Depends on

- [Payoff environments and social choice correspondences](payoff-environments-and-social-choice-correspondences.md)
- [Type spaces with known payoff types](type-spaces-with-known-payoff-types.md)
- [Interim and ex post implementability](interim-and-ex-post-implementability.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 4, Proposition 1 and its proof (pp. 1792–1793).
