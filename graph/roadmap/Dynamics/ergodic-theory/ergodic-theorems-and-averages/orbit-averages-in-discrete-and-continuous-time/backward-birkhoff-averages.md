# Backward Birkhoff averages have the forward limit

**Lemma (Paulin, Exercise E.15(2), p. 67).** Let $(X,\mathcal B,\mu)$ be a finite measure space, let $T:X\to X$ be an invertible measure-preserving map with measurable inverse, and let $f:X\to\mathbb R$ be integrable. For $\mu$-almost every $x$, the two averages

$$
\frac{1}{n}\sum_{k=0}^{n-1}f(T^{-k}x)
\qquad\text{and}\qquad
\frac{1}{n}\sum_{k=0}^{n-1}f(T^kx)
$$

converge to the same limit as the positive integer $n$ tends to infinity. Here $T^{-k}$ is the $k$-fold iterate of the inverse map, and both sums include $f(x)$ at $k=0$.

## Proof depends on

- [The finite-measure Birkhoff limit as conditional expectation](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md) identifies both limits as the conditional expectation of $f$ on the invariant $\sigma$-algebra, which is the same modulo null sets for $T$ and $T^{-1}$.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=67), preliminary 2026–27 course, Exercise E.15(2), p. 67.
