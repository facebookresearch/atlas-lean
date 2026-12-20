# D'Alembert's formula for the wave equation on the line

Let $f : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable and let $g : \mathbb{R} \to \mathbb{R}$ be continuously differentiable. Then the Cauchy problem

$$
u_{tt} = u_{xx}, \qquad u(0, \cdot) = f, \qquad u_t(0, \cdot) = g
$$

has exactly one classical solution $u : \mathbb{R}^2 \to \mathbb{R}$, namely

$$
u(t, x) = \frac{1}{2} \bigl[ f(x + t) + f(x - t) \bigr] + \frac{1}{2} \int_{-t}^{t} g(x + s)\, ds \qquad \text{for all } (t, x) \in \mathbb{R}^2,
$$

where for $t < 0$ the integral is oriented, $\int_{-t}^{t} = -\int_{t}^{-t}$.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Equal partial derivatives make a function constant on the lines $x + y = c$](../../real-functions/multivariable-calculus/apply-eq-apply-add-zero-of-fderiv-eq.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (file dated June 9, 2003), Theorem 37.9 and Eq. (37.13), §37.1, p. 792, with the problem (37.12) on p. 791, in the [author's copy of Parts XI and after](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
- J. Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=172), Aalto University, 2025, §6.2, (6.2), Theorem 6.4 and Remarks 6.5(2)–(5), pp. 167–170: the forward one-dimensional formula, its $C^2$ displacement and $C^1$ velocity hypotheses, regularity and uniqueness. The theorem is stated; its verification by differentiation is posed as an exercise in Theorem 6.4.
- V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), APM346, PDF snapshot of 7 June 2021, §§2.3.2–2.3.3, (2.3.7)–(2.3.14), pp. 46–47, and §2.4.3, Remark 2.4.1(b), p. 56: the characteristic derivation and validity for either sign of time. Here $c=1$ and the velocity integral is written with $y=x+s$.
