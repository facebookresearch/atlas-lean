# Existence disc for a scalar analytic initial-value problem

Let $a,b\in\mathbb C$ and $r,s>0$. Suppose $f$ is scalar-valued, holomorphic and bounded on the bidisc $B=\{(z,w): |z-a|<r,\ |w-b|<s\}$, and put $M=\sup_{B}|f|$. On the disc

$$
|z-a|<r,\qquad M|z-a|<s
$$

there is exactly one analytic solution of $w'(z)=f(z,w(z))$ with $w(a)=b$.

## Depends on

- [Open balls in the complex plane](../../../Topology/metric-spaces/metric-open-ball.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Proof depends on

- [Cauchy estimate for the first derivative on a ball](../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-fderiv-le-of-forall-mem-closed-ball.md)
- [Chain rule for Fréchet derivatives](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Existence of a primitive on an open disc](../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/square-roots-of-meromorphic-functions/primitive-on-an-open-disc.md)
- [Fundamental theorem of contour integration](../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)
- [ML estimate for contour integrals](../cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Factorial bound for Picard iterates of two curves](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/factorial-bound-for-picard-iterates-of-two-curves.md)
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): summability of $x^n/n!$.
- [Weierstrass M-test](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Weierstrass convergence theorem for derivatives](../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md)
- [Cauchy's theorem for a curve minus small circles](../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Expansion

Attach the complex Picard iteration estimates for the bidisc used in §4.1, pp. 112–113.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, Theorem 4.1 and (4.9), p. 113, via (4.7) and the discussion on p. 112. The radius condition is written without division: for $M>0$ it is (4.9); for $M=0$ the field vanishes and the solution is constant on the full base disc (compare the zero-bound convention after (2.16), p. 37).

## Related topics

- [Picard iterates converge](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)
