# Mixed endpoint conditions for the Volterra adjoint product

Let $V$ be Volterra integration on $H=L^2([0,1],dx;\mathbb C)$. Suppose $\lambda>0$ is real and $0\ne f\in H$ satisfies $V^*Vf=\lambda f$. Then $f$ has a smooth representative $u$ on $[0,1]$ satisfying

$$
\lambda u''(x)=-u(x)\quad (0<x<1),\qquad u'(0)=0,\qquad u(1)=0,
$$

where the derivative at zero is from the right. In particular, $u(x)=a\cos(x/\sqrt\lambda)$ for some $a\in\mathbb C\setminus\{0\}$, and $1/\sqrt\lambda=(k+\tfrac12)\pi$ for some integer $k\ge 0$.

## Depends on

- [Volterra integration on the unit interval](unit-interval-integration.md)
- [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenvectors](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)

## Proof depends on

- [The adjoint integration formula](backward-integration.md) and [the integral formula for the product](adjoint-product-kernel.md)
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Differentiation at the variable endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) and [reversal of the limits](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Uniqueness for a linear system on a compact interval](../../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md)
- [Derivative of cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md) and [derivative of sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Zeros of cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-cosine.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=78), 2018–19 course notes, §1.9, solution of E.14(4), p. 78, from the estimate for nonzero $\lambda$ through the determination of $k$.
