# Divergence test for stability of a planar periodic orbit

Let $f$ be a $C^1$ vector field on an open subset of $\mathbb R^2$, and let $\gamma$ be a nonconstant periodic solution of least positive period $T$. Set

$$
I=\int_0^T\bigl(\partial_1 f_1+\partial_2 f_2\bigr)(\gamma(t))\,dt.
$$

If $I<0$, the orbit traced by $\gamma$ is asymptotically stable. If $I>0$, it is unstable, meaning that it is not stable as an orbit.

## Depends on

- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Is Periodic Orbit](../../lyapunov-s-direct-method/is-periodic-orbit.md)
- [Stability of a periodic orbit as a set](stability-of-a-periodic-orbit-as-a-set.md)
- [Asymptotic stability of a periodic orbit](asymptotic-stability-of-a-periodic-orbit.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Neutral direction of the time-period map](neutral-direction-of-the-time-period-map.md)
- [One-period determinant from divergence along the orbit](one-period-determinant-from-divergence.md)

## Expansion

Attach the equivalence with stability of the section return map and the identification of its single planar derivative with the time-period determinant, using Lemma 12.2, Theorem 12.4 and Corollary 12.5 in §12.2, pp. 317–318, and the fixed-point test of Theorem 10.1.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), AMS Graduate Studies in Mathematics 140, §12.2, pp. 318–319, Corollary 12.5, (12.10)–(12.11), and Lemma 12.6, (12.12); the stability convention is §12.1, p. 315, (12.1).
