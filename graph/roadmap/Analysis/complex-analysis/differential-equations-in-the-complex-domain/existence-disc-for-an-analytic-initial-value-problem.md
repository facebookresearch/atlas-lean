# Existence disc for a scalar analytic initial-value problem

Let $a,b\in\mathbb C$ and $r,s>0$. Suppose $f$ is scalar-valued, holomorphic and bounded on the bidisc $B=\{(z,w): |z-a|<r,\ |w-b|<s\}$, and put $M=\sup_{B}|f|$. On the disc

$$
|z-a|<r,\qquad M|z-a|<s
$$

there is exactly one analytic solution of $w'(z)=f(z,w(z))$ with $w(a)=b$.

The steps of the proof are in [Picard iteration in the complex domain](complex-picard-iteration/README.md). In the pinned Mathlib, `Complex.dist_le_div_mul_dist_of_mapsTo_ball` is a Schwarz-type bound for bounded holomorphic maps of a disc, and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` is the identity theorem on a connected open set.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Proof depends on

- [Complex Picard iterates converge where the field is Lipschitz](complex-picard-iteration/picard-iterates-converge-where-the-field-is-lipschitz.md)
- [Hartogs' theorem on separate analyticity on an open set](../several-complex-variables/hartogs-theorem-on-separate-analyticity/separate-analyticity-on-an-open-set.md): a function holomorphic in each variable is holomorphic in both.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, Theorem 4.1 and (4.9), p. 113, via (4.7) and the discussion on p. 112. The radius condition is written without division: for $M>0$ it is (4.9); for $M=0$ the field vanishes and the solution is constant on the full base disc (compare the zero-bound convention after (2.16), p. 37).

## Related topics

- [Picard iterates converge](../../ordinary-differential-equations/picard-iteration/picard-iterates-converge.md)
