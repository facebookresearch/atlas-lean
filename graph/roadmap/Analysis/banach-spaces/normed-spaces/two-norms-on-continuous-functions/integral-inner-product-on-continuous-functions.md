# Integral inner product on continuous functions

Let $I=[a,b]$ with $a,b\in\mathbb{R}$ and $a<b$, and let $C(I)$ be the space of complex-valued continuous functions on $I$. The inner product space $L^2_{\mathrm{cont}}(I)$ has $C(I)$ as its vector space, with its usual pointwise operations, with inner product and associated norm

$$
\langle f,g\rangle=\int_a^b\overline{f(t)}\,g(t)\,dt,\qquad
\|f\|_2=\left(\int_a^b |f(t)|^2\,dt\right)^{1/2}.
$$

The inner product is positive definite and conjugate-linear in the first argument. Its associated norm is $\|f\|_2=\sqrt{\operatorname{Re}\langle f,f\rangle}$. Integrals use Lebesgue measure, with functions extended constantly beyond the interval endpoints.

## Expansion

Statement prerequisites:

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Normed vector space](../normed-space.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=35), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.2, p. 14, the convention for $C(I)$; §0.3, p. 21, (0.36)–(0.37) (scalar convention and induced norm), and pp. 23–24, (0.49) and the notation following it.

## Related topics

- [Compact Support Inner Product Space](../../../not-yet-classified/completion/compact-support-inner-product-space.md): the integral pairing on compactly supported continuous functions for a regular measure, without a full-support assumption.
- [Compact Support L2 Seminorm sq](../../../not-yet-classified/completion/compact-support-l2-seminorm-sq.md)
