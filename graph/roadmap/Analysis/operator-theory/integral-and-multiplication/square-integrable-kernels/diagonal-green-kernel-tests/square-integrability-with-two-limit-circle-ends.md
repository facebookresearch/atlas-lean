# Square integrability with two limit-circle ends

Suppose both endpoints of the Sturm–Liouville expression are limit circle. For a separated self-adjoint realization $A$ and $z\in\rho(A)$, its canonical resolvent kernel is square integrable on the weighted square:

$$\int_a^b\int_a^b|G(z,x,y)|^2r(y)r(x)\,dy\,dx<\infty.$$

In particular $R_A(z)$ is Hilbert–Schmidt and compact. This assertion does not require the endpoints to be regular.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): the finite square integral bounds the operator and gives compactness.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): split into the two order regions and bound each product integral by the full product of the endpoint solutions’ squared norms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=240), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Theorem 9.9, pp. 227–228, and Theorem 9.10, (9.33), p. 228; Lemma 9.7, (9.28), p. 224.
