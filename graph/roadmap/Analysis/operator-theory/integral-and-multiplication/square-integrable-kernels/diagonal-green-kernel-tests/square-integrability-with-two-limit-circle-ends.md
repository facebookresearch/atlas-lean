# Square integrability with two limit-circle ends

Suppose both endpoints of the Sturm–Liouville expression are limit circle. For a separated self-adjoint realization $A$ and $z\in\rho(A)$, its canonical resolvent kernel is square integrable on the weighted square:

$$\int_a^b\int_a^b|G(z,x,y)|^2r(y)r(x)\,dy\,dx<\infty.$$

In particular $R_A(z)$ is Hilbert–Schmidt and compact. This assertion does not require the endpoints to be regular.

## Depends on

- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md)
- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md): the all-parameter limit-circle criterion at both ends gives $u_a(z),u_b(z)\in L^2(I,r\,dx)$ at the chosen resolvent point, including when $z$ is real (Theorem 9.9).
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): the finite square integral bounds the operator and gives compactness.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): On the two order regions in (9.28), each product integral is bounded by $\|u_a\|_2^2\|u_b\|_2^2/|W(u_b,u_a)|^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=240), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Theorem 9.9, pp. 227–228, and Theorem 9.10, (9.33), p. 228; Lemma 9.7, (9.28), p. 224.
