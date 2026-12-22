# Duhamel formula for a forced wave equation in Hilbert space

Let $H$ be a complex Hilbert space and $A$ a nonpositive self-adjoint operator on $H$. Write $B=\sqrt{-A}$ and $S_A(s)=\sin(sB)/B$ for the wave sine propagator. Suppose $f:\mathbb R\to H$ takes values in $D(B)$ and, at every $t\in\mathbb R$,

$$
\lim_{s\to t}\big(\|f(s)-f(t)\|_H+\|Bf(s)-Bf(t)\|_H\big)=0.
$$

The function

$$
u(t)=\int_0^t S_A(t-s) f(s)\,ds
$$

solves the forced wave equation with zero initial displacement and velocity: $u(t)\in D(A)$, $u''(t)=Au(t)+f(t)$, and $u(0)=u'(0)=0$. Derivatives and the integral take values in $H$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the square root $\sqrt{-A}$ and bounded Borel functions of it.
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sine propagator for an abstract wave equation](abstract-wave-sine-propagator.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

- Prove that $\frac{d}{dt} S_A(t) h = \cos(tB) h$ for $h \in H$ (used without proof in Driver, 2003, proof of Theorem 46.5, p. 971).
- Prove that $\frac{d}{dt} \cos(tB) h = -\sin(tB) B h$ for $h \in D(B)$ (used without proof in Driver, 2003, proof of Theorem 46.5, p. 971).
- Prove that $\dot u(t) = \int_0^t \cos((t - s)B) f(s)\, ds$ (Driver, 2003, proof of Theorem 46.5, p. 971).
- Prove that $\ddot u(t) = f(t) - \int_0^t \sin((t - s)B) B f(s)\, ds$ (Driver, 2003, proof of Theorem 46.5, p. 971).
- Prove that $u(t) \in D(A)$ and $A u(t) = -\int_0^t \sin((t - s)B) B f(s)\, ds$ (used without proof in Driver, 2003, proof of Theorem 46.5, p. 971).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 46, §46.2, equation (46.6), printed p. 970, and Theorem 46.5, printed p. 971, with the differentiation calculation ending on p. 972; the operator hypotheses are those of Theorem 46.1, p. 967.
