# A Cauchy sequence with no continuous integral-norm limit

On $[0,2]$ consider the continuous functions

$$
r_n(x)=\min\{1,\max\{0,1+n(x-1)\}\},\qquad n=1,2,\ldots .
$$

These functions form a Cauchy sequence for the norm $\|f\|_2=(\int_0^2|f(x)|^2\,dx)^{1/2}$, but there is no $g\in C([0,2];\mathbb C)$ with $\|r_n-g\|_2\to0$. In particular the continuous functions on this interval are not complete in the integral norm.

Both claims follow from the two steps below by the triangle inequality for the integral seminorm, which in the pinned Mathlib is `MeasureTheory.eLpNorm_sub_le` (with $p=2$).

## Depends on

- [Integral inner product on continuous functions](integral-inner-product-on-continuous-functions.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [The ramps converge to the step function in the integral sense](ramps-converge-to-the-step-function-in-the-integral-sense.md)
- [No continuous function is at integral distance zero from the step function](no-continuous-function-at-integral-distance-zero-from-the-step-function.md)
- [Integral inner product on continuous functions](integral-inner-product-on-continuous-functions.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, read in the [author's PDF](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36) (page numbers from that version): §0.3, p. 24, example (0.52) and the paragraph directly following it; §0.4, p. 26, opening observation.
