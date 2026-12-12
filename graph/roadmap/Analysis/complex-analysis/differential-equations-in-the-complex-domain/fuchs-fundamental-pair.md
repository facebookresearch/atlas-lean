# Fuchs’s fundamental pair at a regular singular point

Suppose that the coefficients of $y''+py'+qy=0$ are holomorphic in a punctured neighborhood of $0$, with $zp$ and $z^2q$ holomorphic across $0$. Let $\alpha_1,\alpha_2$ be the indicial roots with $\operatorname{Re}\alpha_1\ge\operatorname{Re}\alpha_2$. Using the principal logarithm on the slit neighborhood, the solution space has a basis of the following form:

- If $\alpha_1-\alpha_2\notin\mathbb Z_{\ge0}$, the basis consists of $y_1(z)=z^{\alpha_1}h_1(z)$ and $y_2(z)=z^{\alpha_2}h_2(z)$.
- If $\alpha_1-\alpha_2=m\in\mathbb Z_{\ge0}$, one can take $y_1(z)=z^{\alpha_1}h_1(z)$ and $y_2(z)=z^{\alpha_2}h_2(z)+c\,y_1(z)\log z$. The complex constant $c$ must be nonzero for $m=0$ but can vanish for $m>0$.

In each case $h_1$ and $h_2$ are analytic at $0$ and both take the value $1$ there. Each Taylor series has radius at least the lesser of the convergence radii of the two coefficient expansions for $zp$ and $z^2q$.

## Depends on

- [Indicial equation and characteristic exponents of a second-order equation](indicial-equation-and-characteristic-exponents.md)
- [Regular singular point of a second-order linear equation](fuchs-pole-condition-for-a-scalar-equation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Coefficient identity for a scalar Frobenius solution](frobenius-coefficient-identity.md)
- [The first Frobenius solution at a regular singular point](frobenius-method-for-second-order-equations/first-frobenius-solution.md)
- [A second solution by variation of constants](frobenius-method-for-second-order-equations/second-solution-by-variation-of-constants.md)
- [Geometric bound for the Frobenius coefficients](frobenius-method-for-second-order-equations/geometric-bound-for-the-frobenius-coefficients.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, Theorem 4.5 and its proof, pp. 119–120, (4.48)–(4.49); branch (4.23), p. 116.

## Related topics

- [Bessel function of the first kind](../../special-functions/bessel-functions/bessel-j.md)
