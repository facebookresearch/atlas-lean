# The maximum norm controls the integral norm

For $a<b$ and every [continuous](../../../../Topology/topological-spaces/continuous-map.md) $f:[a,b]\to\mathbb C$, the integral norm $\|f\|_2$ (the norm of the [integral inner product](integral-inner-product-on-continuous-functions.md)) and the maximum norm $\|f\|_\infty$ (the [supremum norm](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md) on $[a,b]$) satisfy

$$
\|f\|_2\le \sqrt{b-a}\,\|f\|_\infty,
\qquad \|f\|_\infty=\max_{a\le t\le b}|f(t)|.
$$

Here $\sqrt{\cdot}$ is the [real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.2, p. 14, (0.19); §0.3, pp. 23–24, (0.49)–(0.51).

## Related topics

- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): the general comparison uses the essential supremum when $q=\infty$.
