# Differentiating the product Cauchy integral in the Hartogs figure

Let $m,k\ge1$, $0<a<c<1$, and let $f(\xi,w)$ be jointly holomorphic for $a<|\xi_j|<1$ in every one of the $m$ shell coordinates and $w\in\mathbb D^k$, with $\mathbb D$ the unit disc. Write $T_c=\{\xi:|\xi_j|=c\ \text{for every }j\}$. For $z\in(c\mathbb D)^m$ put $K(\xi,z)=\prod_{j=1}^m(\xi_j-z_j)^{-1}$. Define the normalized integral of a density $q$ by

$$I_c(q)=(2\pi i)^{-m}\int_{T_c} q(\xi)\,d\xi_1\cdots d\xi_m,$$

an iterated integral over the positively oriented coordinate circles in their given order. Then $F(z,w)=I_c(f(\cdot,w)K(\cdot,z))$ is jointly holomorphic on $(c\mathbb D)^m\times\mathbb D^k$, that is, complex differentiable in all $m+k$ coordinates together. Its two kinds of first partial derivatives are

$$\partial_{z_j}F=I_c\!\left(\frac{f(\cdot,w)K(\cdot,z)}{\xi_j-z_j}\right),\qquad \partial_{w_\ell}F=I_c\!\left((\partial_{w_\ell}f)(\cdot,w)K(\cdot,z)\right).$$

The first differentiates only the kernel and the second only the boundary data. Neither requires $f$ at the interior point $(z,w)$.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Curve Integral circle Path](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Holomorphic functions of several variables are continuously differentiable](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-one-of-differentiable-on-pi.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

A good expansion links:

- The iterated integral over the positively oriented coordinate circles of $T_c$ of a continuous density equals the integral of the parametrized density over the angular cube $[0,2\pi]^m$.
- Complex differentiability of an integral over a compact parameter cube when the integrand is holomorphic in the complex variables with a jointly continuous derivative, with the derivative taken under the integral.
- Uniform continuity of a continuous function on a compact set.

## Related topics


- [Holomorphic dependence of Cauchy coefficients on a parameter](differentiable-on-cauchy-coefficient-of.md): the one-circle coefficient theorem uses a fixed center and entire slices; here the evaluation point in the product kernel moves and the data need only be given on a shell.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=49), v4.5 (December 9, 2026), §2.1, proof of Theorem 2.1.4: definition of the fixed product-contour integral on the Hartogs figure, p. 49.

The main result is derived here.
