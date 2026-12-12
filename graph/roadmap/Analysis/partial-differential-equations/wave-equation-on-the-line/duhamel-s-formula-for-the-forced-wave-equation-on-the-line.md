# Duhamel's formula for the forced wave equation on the line

Let $f : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable, let $g : \mathbb{R} \to \mathbb{R}$ be continuously differentiable, and let $h : \mathbb{R}^2 \to \mathbb{R}$ be continuous, with partial derivative $h_x(t, x) = \partial_x h(t, x)$ existing at every point of $\mathbb{R}^2$ and continuous on $\mathbb{R}^2$. Then the Cauchy problem

$$
u_{tt} = u_{xx} + h, \qquad u(0, \cdot) = f, \qquad u_t(0, \cdot) = g
$$

has exactly one classical solution $u : \mathbb{R}^2 \to \mathbb{R}$, namely

$$
u(t, x) = \frac{1}{2} \bigl[ f(x + t) + f(x - t) \bigr] + \frac{1}{2} \int_{-t}^{t} g(x + s)\, ds + \frac{1}{2} \int_{0}^{t} \int_{x - t + \tau}^{x + t - \tau} h(\tau, y)\, dy\, d\tau
$$

for all $(t, x) \in \mathbb{R}^2$, where integrals whose upper limit is below the lower one are oriented ($\int_a^b = -\int_b^a$).

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): uniqueness, applied to the difference of two solutions.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (file dated June 9, 2003), Theorem 37.10, §37.1, p. 794, with the problem (37.14) and the formula (37.15) on p. 793, in the [author's copy of Parts XI and after](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
