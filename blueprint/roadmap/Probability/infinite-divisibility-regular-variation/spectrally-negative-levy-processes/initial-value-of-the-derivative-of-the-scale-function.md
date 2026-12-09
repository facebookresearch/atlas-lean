# Initial value of the derivative of the scale function

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Lévy–Khintchin triple $(\gamma, \sigma, \nu)$, and let $q \ge 0$. The [$q$-scale function](scale-function.md) $W^{(q)}$ has a right derivative $W^{(q)\prime}(0+)$ at $0$, and

1. $W^{(q)\prime}(0+) = 2/\sigma^2$ if $\sigma > 0$;
2. $W^{(q)\prime}(0+) = +\infty$ if $\sigma = 0$ and $\nu(-\infty, 0) = \infty$;
3. $W^{(q)\prime}(0+) = (\nu(-\infty, 0) + q)/\delta^2$ if $\sigma = 0$ and $\nu(-\infty, 0) < \infty$, where $\delta$ is the drift in the [bounded-variation decomposition](bounded-variation-and-the-drift-decomposition.md) $X_t = \delta t - S_t$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): the triple.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.
- [Bounded variation and the drift decomposition](bounded-variation-and-the-drift-decomposition.md): $\delta$; when $\sigma = 0$ and $\nu$ is finite, the paths have bounded variation.

## Proof depends on

No proof is written here yet.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Lemma 3.2 (with Lemma 2.3 for the existence of the right derivative at $0$).
