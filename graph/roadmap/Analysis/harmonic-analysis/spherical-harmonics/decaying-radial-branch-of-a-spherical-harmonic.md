# The decaying radial branch of a spherical harmonic

Let $Y$ be a nonzero spherical harmonic of degree $\ell\ge0$ on the unit sphere in $\mathbb R^3$. Write $r=|x|$ and $\omega=x/r$. Among harmonic fields of the form $u(x)=R(r)Y(\omega)$ on $r>0$, those that tend to zero at infinity have radial factor

$$R(r)=C r^{-\ell-1}.$$

In particular, if $Y$ is the restriction of a harmonic homogeneous polynomial $H_\ell$ of degree $\ell$, the decaying solution with angular value $Y$ at radius one is

$$u(x)=\frac{H_\ell(x)}{|x|^{2\ell+1}},\qquad x\ne0.$$

For degree two, the angular basis obtained from the numerators $xy,xz,yz,x^2-y^2,x^2-z^2$ therefore gives an exterior basis with common denominator $r^5$.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the round metric on the unit sphere: the sign convention is $-\Delta_{S^2}Y=\ell(\ell+1)Y$.
- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md): a harmonic homogeneous polynomial is annihilated by the Euclidean polynomial Laplacian and scales by the degree power of the radius.

## Proof depends on

- [Spherical harmonics on the round sphere](README.md): the angular eigenvalue on the unit two-sphere is $\ell(\ell+1)$ for the nonnegative spherical Laplacian.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): apply the Euclidean Laplacian in spherical coordinates to the product $R(r)Y(\omega)$. The resulting radial equation is $r^2R^{\prime\prime}+2rR^\prime-\ell(\ell+1)R=0$. Its two independent power solutions have exponents $\ell$ and $-\ell-1$; only the latter decays, including when $\ell=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=282), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.2, p. 272, the radial power equation and Table 8.2. See (8.1.1)–(8.1.4), p. 269, for the spherical-coordinate separation and Table 8.1, p. 270, for the harmonic polynomial basis. The exponent $2\ell+1$ in Cartesian coordinates uses homogeneity of the numerator.
