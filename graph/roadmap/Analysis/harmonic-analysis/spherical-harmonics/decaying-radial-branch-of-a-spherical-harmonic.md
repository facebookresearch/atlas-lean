# The decaying radial branch of a spherical harmonic

Let $Y$ be a nonzero spherical harmonic of degree $\ell\ge0$ on the unit sphere in $\mathbb R^3$, that is, the restriction of a harmonic homogeneous polynomial $H_\ell$ of that degree. Write $r=|x|$ and $\omega=x/r$. Among harmonic fields of the form $u(x)=R(r)Y(\omega)$ on $r>0$, those that tend to zero at infinity have radial factor

$$R(r)=C r^{-\ell-1}.$$

Normalizing the radial factor by $R(1)=1$ gives $r^{-\ell-1}Y(\omega)$. Since $H_\ell(x)=r^\ell Y(\omega)$, the same field in Cartesian coordinates is

$$u(x)=\frac{H_\ell(x)}{|x|^{2\ell+1}},\qquad x\ne0.$$

For degree two, the angular basis obtained from the numerators $xy,xz,yz,x^2-y^2,x^2-z^2$ therefore gives an exterior basis with common denominator $r^5$.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the round metric on the unit sphere: the sign convention is $-\Delta_{S^2}Y=\ell(\ell+1)Y$.
- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md): a harmonic homogeneous polynomial is annihilated by the Euclidean polynomial Laplacian and scales by the degree power of the radius.

## Proof depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): to recover the separated radial equation in Cartesian coordinates, write $RY=b(r)H_\ell(x)$ with $b(r)=r^{-\ell}R(r)$. Differentiating $H_\ell(tx)=t^\ell H_\ell(x)$ at $t=1$ gives $x\cdot\nabla H_\ell=\ell H_\ell$. Using $\partial_i r=x_i/r$, the product rule and $\Delta H_\ell=0$ gives $\Delta(bH_\ell)=H_\ell[b''+(2\ell+2)b'/r]$. At each radius use a direction where $Y\ne0$. Thus $(r^{2\ell+2}b')'=0$, so $R(r)=A r^\ell+B r^{-\ell-1}$. Decay forces $A=0$, also when $\ell=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=282), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.2, p. 272, the radial power equation and Table 8.2. See (8.1.1)–(8.1.4), p. 269, for the spherical-coordinate separation and Table 8.1, p. 270, for the harmonic polynomial basis. The prose on p. 272 gives the radial exponent for every degree; Table 8.2 lists the exterior basis only in degrees zero through two. The all-degree Cartesian expression above rewrites the radial branch by homogeneity.
