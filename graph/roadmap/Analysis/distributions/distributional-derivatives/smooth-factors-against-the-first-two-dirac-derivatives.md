# A smooth factor times the first two derivatives of a Dirac mass

Fix $a\in\mathbb R$ and $g\in C^\infty(\mathbb R;\mathbb C)$. A test $\varphi$ is a smooth compactly supported complex-valued function on the line; distributions are continuous complex-linear functionals on these tests. Write $\delta_a(\varphi)=\varphi(a)$ and $(gT)(\varphi)=T(g\varphi)$. Primes denote differentiation in the real coordinate, in the distributional sense for $\delta_a$. Then

$$g\delta_a'=g(a)\delta_a'-g'(a)\delta_a,$$

$$g\delta_a''=g(a)\delta_a''-2g'(a)\delta_a'+g''(a)\delta_a.$$

The first product depends only on $g(a),g'(a)$, and the second only on $g(a),g'(a),g''(a)$. In contrast, $g\delta_a=g(a)\delta_a$.

## Depends on

- [Complex Distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/tempered-distributions-and-tempered-holomorphic/tempered-distribution-section-models/complex-distribution.md): use the continuous complex-linear dual of the space of compactly supported smooth complex tests, with ambient open set the whole real line.
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): the test space admits complex values. For any test $\varphi$, $g\varphi$ is smooth and its support is contained in the compact support of $\varphi$.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): $g$ is smooth on the real line, without a compact-support assumption.

## Proof depends on

- [Distribution Derivative](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/tempered-distributions-and-tempered-holomorphic/tempered-distribution-section-models/distribution-derivative.md): evaluate each Dirac derivative on the test function multiplied by the smooth factor.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md) and [Second-order Leibniz rule](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-pderiv-mul.md): expand the first and second derivatives of the multiplied test at the support point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=344), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1, Definition 11.1.1(a), p. 330 (tests), Definition 11.1.3(a), p. 331 (complex-linear pairing), Example 11.1.1, p. 332 (evaluation at zero), and Definition 11.1.6, (11.1.7), p. 333 (translation). Evaluation at $a$ is posed as an exercise in Exercise 11.1.2(b), p. 333. Differentiation and multiplication are defined in Definitions 11.1.8–11.1.9, (11.1.9)–(11.1.10), p. 334. The first Dirac derivative and the undifferentiated multiplier identity are posed as exercises in Exercises 11.1.4(b) and 11.1.5(b), respectively. Computing the two displayed products is posed as an exercise in Exercise 11.1.5(c), p. 334; the test-function calculation above proves them here.
