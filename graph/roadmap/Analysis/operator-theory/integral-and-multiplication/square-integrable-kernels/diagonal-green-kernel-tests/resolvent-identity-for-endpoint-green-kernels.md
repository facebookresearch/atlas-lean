# Resolvent identity for endpoint Green kernels

For the canonical kernel $G$ of the separated self-adjoint realization $A$, let $z,w\in\rho(A)$. For interior $x,y$ the difference at those two parameters is

$$G(z,x,y)-G(w,x,y)=(z-w)\int_a^b G(z,x,t)G(w,t,y)r(t)\,dt.$$

The integration is over the shared spatial variable. The second kernel is taken at $w$, not automatically at $\bar z$.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): For fixed interior $x,y$, the row and column are each in weighted $L^2$: the endpoint formula is a multiple of the corresponding endpoint solution near each end. Thus their product is integrable; neither full kernel need be square integrable.

## Expansion

Attach the unbounded-operator first resolvent identity (2.84), p. 85, and its pointwise kernel form for the canonical representatives used at the start of the proof of Lemma 9.12, p. 229.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, proof of Lemma 9.12, first displayed identity on p. 229; §2.4, (2.84), p. 85, for the sign of the first resolvent identity; §9.2, (9.27)–(9.28), p. 224.
