# A Frobenius pair characterizes the pole bounds of a second-order equation

Suppose $p,q$ are holomorphic on a punctured disc about $0$. The equation $y''+py'+qy=0$ has a fundamental pair of Frobenius form at $0$ if and only if $zp$ and $z^2q$ extend holomorphically to $0$.

Here a pair of Frobenius form on a slit neighborhood consists of two independent solutions

$$
y_1=z^{\alpha_1}h_1(z),\qquad y_2=z^{\alpha_2}h_2(z)+c\,y_1(z)\log z,
$$

where the exponents are ordered by nonincreasing real part, the logarithm and powers use the principal branch, and $h_1,h_2$ are analytic at $0$ with $h_1(0)=h_2(0)=1$. The log coefficient is zero if $\alpha_1-\alpha_2\notin\mathbb Z_{\ge0}$ and nonzero if the exponents coincide.

## Depends on

- [Regular singular point of a second-order linear equation](fuchs-pole-condition-for-a-scalar-equation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.
- [Holomorphic functions on open subsets of the complex plane](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Analyticity at a point](../../calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md)
- [Principal complex powers](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)

## Proof depends on

- [Fuchs’s fundamental pair at a regular singular point](fuchs-fundamental-pair.md)
- [Derivative of the principal complex power with respect to its base](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/differentiating-complex-powers-in-both-arguments/the-joint-strict-derivative-of-a-power.md)
- [Logarithmic derivative of a complex function](../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/complex-logarithmic-derivative.md)
- [Logarithmic derivative of a product of nonvanishing factors](../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md)
- [Identity principle for analytic functions on a connected set](../analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Expansion

Attach the logarithmic derivative identities for the first solution and the derivative of the solution ratio in the proof of Theorem 4.6, p. 122.

Also needed is the factorization $(y_2/y_1)'(z)=z^{\alpha_2-\alpha_1-1}u(z)$ on a smaller slit disc, with $u$ analytic at $0$ and $u(0)\ne 0$, including when the exponents coincide.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.2, Theorem 4.6, p. 121 and proof, p. 122; forms (4.48)–(4.49), pp. 119–120.
