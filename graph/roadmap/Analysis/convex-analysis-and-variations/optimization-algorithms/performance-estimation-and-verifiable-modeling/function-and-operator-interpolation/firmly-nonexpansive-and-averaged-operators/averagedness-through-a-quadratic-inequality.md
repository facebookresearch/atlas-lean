# Averagedness through a quadratic inequality

Let $H$ be a real inner product space, let $D \subseteq H$, possibly empty, let $\alpha \in (0, 1]$ and let $T \colon D \to H$. Write $I$ for the identity, so that $(I - T)x = x - Tx$. Then $T$ is [$\alpha$-averaged](averaged-operators.md) if and only if for all $x, y \in D$

$$
\|Tx - Ty\|^2 + \frac{1 - \alpha}{\alpha}\|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2.
$$

The operator $T$ is not assumed to be nonexpansive.

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Proposition 4.35, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
- P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive operators", [arXiv:1407.5100v2](https://arxiv.org/abs/1407.5100v2), 2014, Proposition 2.1, p. 2, for $D$ nonempty, $\alpha \in (0, 1)$ and $T$ nonexpansive.
