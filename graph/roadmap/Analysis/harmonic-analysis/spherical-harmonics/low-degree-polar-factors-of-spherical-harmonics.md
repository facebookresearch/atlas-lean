# Low-degree polar factors of spherical harmonics

On the unit sphere in $\mathbb R^3$, let $\phi\in(0,\pi)$ be the polar angle and $m$ the integer azimuthal order. The polar equation for degree $\ell$ is

$$
\Phi''+\cot\phi\,\Phi'+\left(\ell(\ell+1)-\frac{m^2}{\sin^2\phi}\right)\Phi=0.
$$

Put $z=\cos\phi$ and $s=\sin\phi$. For each pair below, the solutions of the form $\Phi(\phi)=L(z,s)$, with $L$ a real polynomial of total degree at most $\ell$, are exactly the real multiples of the listed factor:

| Degree $\ell$ | Order $\lvert m\rvert$ | Polar factor |
|---|---|---|
| $0$ | $0$ | $1$ |
| $1$ | $0$ | $z$ |
| $1$ | $1$ | $s$ |
| $2$ | $0$ | $3z^2-1$ |
| $2$ | $1$ | $sz$ |
| $2$ | $2$ | $s^2$ |
| $3$ | $0$ | $5z^3-3z$ |

The first three degrees include all allowed integer orders; the degree-three entry concerns only the zonal mode $m=0$. These are polar factors, not normalized functions on the sphere. Opposite orders use the same polar equation.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): for a separated mode of the round Laplacian with azimuthal factor $e^{im\theta}$, the polar equation above carries the eigenvalue $\ell(\ell+1)$ of the nonnegative operator.

## Proof depends on

- [Abel’s identity for solutions of a scalar linear equation](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md): first verify each listed factor by differentiating its polynomial with $D=-s\partial_z+z\partial_s$. Substitution gives $s^2D^2L+szDL+(\ell(\ell+1)s^2-m^2)L=0$ on $z^2+s^2=1$. Now fix a row and pair its factor with any other polynomial solution. In the open polar interval the coefficient of the first derivative is $\cot\phi$, so Abel’s identity makes $\sin\phi$ times their Wronskian constant. Both factors and their first derivatives stay bounded as $\phi\downarrow0$ because they are trigonometric polynomials. The constant must therefore vanish.
- [Testing independence of solutions at one point](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md): the coefficients of the polar equation are continuous on $(0,\pi)$, even though they may be singular at its endpoints. The zero Wronskian forces linear dependence on the entire open interval. Since each listed factor is nonzero as a function, it spans the claimed space.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=288), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8. Finding the polynomial polar factors in these seven cases is posed as an exercise in Problem 2(a)–(d), printed pp. 278–279. The separated angular equations, allowed orders and associated Legendre formulas appear in §8.1, (8.1.6)–(8.1.13), printed p. 271.
