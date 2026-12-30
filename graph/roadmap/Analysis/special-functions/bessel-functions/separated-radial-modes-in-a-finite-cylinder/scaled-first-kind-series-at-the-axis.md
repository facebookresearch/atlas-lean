# The scaled first-kind series at the axis

For $\beta>0$ and an integer $\ell\ge0$, put $F(r)=I_\ell(\sqrt\beta\,r)$, where $I_\ell$ is the modified Bessel function of the first kind. Its defining series

$$
F(r)=\sum_{k=0}^\infty \frac{(\sqrt\beta\,r/2)^{2k+\ell}}{k!\,(k+\ell)!}
$$

converges absolutely for every real $r$ and can be differentiated twice term by term. The sum is $C^2$ on $\mathbb R$, is positive for $r>0$ and satisfies

$$
r^2 F''(r)+rF'(r)-(\beta r^2+\ell^2)F(r)=0\qquad(r>0).
$$

Its normalization at the axis is

$$
\lim_{r\downarrow0}\frac{F(r)}{r^\ell}=\frac{(\sqrt\beta/2)^\ell}{\ell!}.
$$

In particular $F(0)=1$ for $\ell=0$ and $F(0)=0$ for $\ell>0$.

## Depends on

- [Modified Bessel function of the first kind](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i.md)
- [Terms of the modified Bessel series](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-term.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [The ratio test for an absolute value](../../../sequences-and-series/convergence/convergence-tests/a-geometric-ratio-bound-gives-cauchy-partial-sum/the-ratio-test-for-an-absolute-value.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)

## Expansion

- Absolute convergence of the series for every real $r$.
- Termwise differentiation of the series through order two on compact intervals.
- The modified Bessel equation for $F$ on $(0,\infty)$.
- The limit of $F(r)/r^\ell$ as $r\downarrow0$.

## Sources

The series properties and normalization at the axis are derived here from the linked definition of $I_\ell$. For the choice of argument $\sqrt\beta\,r$ in the radial equation:

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation, (8.2.13), and its regular radial solution, p. 276; §4.1.2, Proposition 4.1.1, p. 129. See §6.3.1, (6.3.3), p. 219, for the polar Laplacian and Example 4.2.4, p. 133, for the periodic angular factor.
