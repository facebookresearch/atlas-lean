# Differentiating the product Cauchy integral in the Hartogs figure

Let $m,k\ge1$, $0<a<c<1$, and let $f(\xi,w)$ be holomorphic for $a<|\xi_j|<1$ in every one of the $m$ shell coordinates and $w\in\mathbb D^k$, with $\mathbb D$ the unit disc. Write $T_c=\{\xi:|\xi_j|=c\ \text{for every }j\}$. For $z\in(c\mathbb D)^m$ put $K(\xi,z)=\prod_{j=1}^m(\xi_j-z_j)^{-1}$. Define the normalized integral of a density $q$ by

$$I_c(q)=(2\pi i)^{-m}\int_{T_c} q(\xi)\,d\xi_1\cdots d\xi_m,$$

an iterated integral over the positively oriented coordinate circles in their given order. Then $F(z,w)=I_c(f(\cdot,w)K(\cdot,z))$ is jointly holomorphic on $(c\mathbb D)^m\times\mathbb D^k$. Its two kinds of first partial derivatives are

$$\partial_{z_j}F=I_c\!\left(\frac{f(\cdot,w)K(\cdot,z)}{\xi_j-z_j}\right),\qquad \partial_{w_\ell}F=I_c\!\left((\partial_{w_\ell}f)(\cdot,w)K(\cdot,z)\right).$$

The first differentiates only the kernel and the second only the boundary data. Neither requires $f$ at the interior point $(z,w)$.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the parameter domain is a product of open unit discs; each evaluation coordinate stays strictly inside the contour of radius $c$.
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/orientations-of-manifolds/coordinate-wedge.md): integrate the ordered coordinate differentials with each circle traversed counterclockwise.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): joint holomorphy means complex differentiability in all evaluation and parameter coordinates together.

## Proof depends on

- [Curve Integral circle Path](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md): parametrize each circle by $\xi_j=c e^{it_j}$, $0\le t_j\le2\pi$. The contour velocities contribute the fixed factor $\prod_j i\xi_j$ in the angular integral, independent of $(z,w)$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): after this parametrization the integrand is continuous on the compact angular cube for fixed $(z,w)$. The iterated integral equals its integral for the finite product measure.
- [Holomorphic functions of several variables are continuously differentiable](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-one-of-differentiable-on-pi.md): on the shell $f$ and its first derivatives are continuous. Fix an interior $(z,w)$ and take a small closed product neighborhood of it still inside the evaluation domain. There is $\delta>0$ with $|\xi_j-z_j^{\prime}|\ge\delta$ for all evaluation points in this neighborhood and all $\xi\in T_c$.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): on the compact product of $T_c$ and the closed parameter neighborhood, $|f|$ and the norms of its parameter derivatives have finite upper bounds. The denominator bound and bounded circle velocities give a constant bound for the whole parameter derivative of the angular integrand.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): use complex Fréchet differentiation with the angular variables integrated out. The integrand and its derivative are continuous on the compact sets just described and the constant bound is integrable. Differentiation passes under the integral. In direction $z_j$ the factor $(\xi_j-z_j)^{-1}$ differentiates to $(\xi_j-z_j)^{-2}$ with a plus sign; in direction $w_\ell$ only $f(\xi,w)$ varies.

## Related topics

- [Holomorphic dependence of Cauchy coefficients on a parameter](differentiable-on-cauchy-coefficient-of.md): the one-circle coefficient theorem uses a fixed center and entire slices; here the evaluation point in the product kernel moves and the data need only be given on a shell.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=49), v4.5 (December 9, 2026), §2.1, proof of Theorem 2.1.4: definition of the fixed product-contour integral on p. 49 and differentiation in the two blocks on p. 50. Only the shell portion of the Hartogs figure is used in this step. Agreement with the original function is a separate step using its values on the inner block.
