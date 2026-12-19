# Fuchs’s fundamental pair at a regular singular point

Suppose that the coefficients of $y''+py'+qy=0$ are holomorphic in a punctured neighborhood of $0$, with $zp$ and $z^2q$ holomorphic across $0$. Let $\alpha_1,\alpha_2$ be the indicial roots with $\operatorname{Re}\alpha_1\ge\operatorname{Re}\alpha_2$. Using the principal logarithm on the slit neighborhood, the solution space has a basis of the following form:

- If $\alpha_1-\alpha_2\notin\mathbb Z_{\ge0}$, the basis consists of $y_1(z)=z^{\alpha_1}h_1(z)$ and $y_2(z)=z^{\alpha_2}h_2(z)$.
- If $\alpha_1-\alpha_2=m\in\mathbb Z_{\ge0}$, one can take $y_1(z)=z^{\alpha_1}h_1(z)$ and $y_2(z)=z^{\alpha_2}h_2(z)+c\,y_1(z)\log z$. The complex constant $c$ must be nonzero for $m=0$ but can vanish for $m>0$.

In each case $h_1$ and $h_2$ are analytic at $0$ and both take the value $1$ there. Each Taylor series has radius at least the lesser of the convergence radii of the two coefficient expansions for $zp$ and $z^2q$.

## Depends on

- [Indicial equation and characteristic exponents of a second-order equation](indicial-equation-and-characteristic-exponents.md)
- [Regular singular point of a second-order linear equation](fuchs-pole-condition-for-a-scalar-equation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Principal value of a complex power](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)
- [Radius of convergence in terms of uniform coefficient bounds](../../calculus-in-normed-spaces/analytic-maps/radius-of-convergence-of-multilinear-power-serie/the-radius-from-uniform-coefficient-bounds.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [A first-order scalar equation has a normalized power solution exactly when its coefficient has at most a simple pole](simple-pole-criterion-for-a-normalized-power-solution.md)
- [Vanishing of the Wronskian under local linear dependence](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian-eq-zero-of-sum-mul-eventually.md)
- [Existence and uniqueness for analytic linear systems on a simply connected domain](global-solutions-of-analytic-linear-systems.md)
- [Cauchy’s bounds on Taylor coefficients](../cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Norm of a scalar power series coefficient as a multilinear map](../../sequences-and-series/power-series/norm-of-scalar-series-term.md)
- [Analyticity of a power series sum inside its disc of convergence](../../sequences-and-series/power-series/sum-analytic-on-ball-of-convergence.md)
- [Coefficient identity for a scalar Frobenius solution](frobenius-coefficient-identity.md)

## Expansion

Attach the first-order solution used in (4.43)–(4.47) and the coefficient majorization following (4.49) in the proof of Theorem 4.5, pp. 119–120.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.2, Theorem 4.5, pp. 119–120, (4.48)–(4.49); branch (4.23), p. 116.

## Related topics

- [Bessel function of the first kind](../../special-functions/bessel-functions/bessel-j.md)
