# Sufficient statistics and informative signals

Consider a [principal–agent moral hazard problem](principal-agent-first-order-model.md) with outcome $x$, signal $y$, measure $\nu$ and densities $f(x,y\mid a)$.

The outcome $x$ is a **sufficient statistic for $(x,y)$ with respect to $a$** if there are nonnegative measurable functions $g$ and $h$ with $f(x,y\mid a)=g(x,a)\,h(x,y)$ for all $(x,y)$ and all $a\in A$. The signal $y$ is **informative about $a$** when $x$ is not a sufficient statistic for $(x,y)$ with respect to $a$.

When $f$ is differentiable in $a$, with derivative $f_a$, and $a^*\in A$, the signal $y$ is **informative about $a$ at $a^*$** if the likelihood ratio $f_a(x,y\mid a^*)/f(x,y\mid a^*)$ is not equal, almost everywhere with respect to the action law $f(\cdot\mid a^*)\,d\nu$, to a function of $x$ alone.

## Depends on

- [Principal–agent problem and the first-order approach](principal-agent-first-order-model.md)

## Informally uses

- [The Fisher–Neyman factorization theorem](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf-iff-exists-factorizati.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 5, conditions (16) and (17) and the definition of an informative signal.
