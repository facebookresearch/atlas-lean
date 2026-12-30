# Clearing denominators in the averagedness inequality

Let $H$ be a real inner product space, let $D \subseteq H$, let $\alpha > 0$ be a real number, let $T \colon D \to H$ and let $x, y \in D$. Write $I$ for the identity, so that $(I - T)x = x - Tx$. Then

$$
\|Tx - Ty\|^2 + \frac{1 - \alpha}{\alpha}\|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2
$$

if and only if

$$
\|Tx - Ty\|^2 - 2(1 - \alpha)\langle Tx - Ty, x - y \rangle + (1 - 2\alpha)\|x - y\|^2 \le 0.
$$

The equivalence holds for each pair of points separately, and $\alpha > 1$ is allowed.

## Sources

- P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive operators", [arXiv:1407.5100v2](https://arxiv.org/abs/1407.5100v2), 2014, Proposition 2.1 (iii) and (iv), p. 2, for $\alpha \in (0, 1)$ and $T$ nonexpansive.
