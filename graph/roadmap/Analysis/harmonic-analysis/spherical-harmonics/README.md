# Spherical harmonics on the round sphere

- [Low-degree polar factors of spherical harmonics](low-degree-polar-factors-of-spherical-harmonics.md)

On the unit circle the frequencies $k$ and $-k$ have the same Laplace eigenvalue. On the unit sphere $S^n\subset\mathbb R^{n+1}$, $n\ge1$, the analogue of this pair is a whole space: the restrictions of the harmonic homogeneous polynomials of degree $k$. Why do these particular polynomials account for *every* mode, rather than just provide examples of eigenfunctions?

## Separated angular modes

- [Square norm of an associated Legendre angular mode](square-norm-of-an-associated-legendre-mode.md)

## Decomposition by degree

Write $Q(x)=\sum_{i=0}^n x_i^2$ and $\Delta=\sum_{i=0}^n\partial_i^2$. The variables are real; the coefficients and functions may be complex. Denote by $P_k$ the homogeneous polynomials of degree $k$, by $H_k$ the kernel of $\Delta$ in $P_k$, and by $Y_k$ the restrictions of $H_k$ to $S^n$. Use rotation-invariant **probability** measure $\sigma$ on the sphere and the pairing $\langle f,g\rangle=\int f\overline g\,d\sigma$. For $f$ smooth on the sphere, put $\widetilde f(x)=f(x/|x|)$ for $x\ne0$. The round Laplacian is $\Delta_S f=(\Delta\widetilde f)|_{S^n}$; the nonnegative operator is $-\Delta_S$.

Then every homogeneous polynomial $p$ of degree $k$ can be written $p=\sum_{0\le j\le k/2}Q^jh_{k-2j}$ with $h_{k-2j}\in H_{k-2j}$. The spaces $P_k$, $H_k$ and $Y_k$ are finite-dimensional, with

$$
\dim_{\mathbb C}P_k=\binom{k+n}{n},\qquad d_k=\dim_{\mathbb C}H_k=\dim_{\mathbb C}Y_k=(2k+n-1)\frac{(k+n-2)!}{(n-1)!\,k!}\quad(k\ge1),
$$

and $d_0=1$. The Hilbert space $L^2(S^n,\sigma;\mathbb C)$ is the Hilbert sum of the spaces $Y_k$, $k\ge0$, and every $f\in Y_k$ satisfies $-\Delta_Sf=k(k+n-1)f$. These eigenvalues are pairwise distinct, and that of $Y_k$ has multiplicity $d_k$ in this decomposition.

The unit-circle case is the ordinary Fourier basis: for $k>0$ the two complex modes are $e^{ik\theta}$ and $e^{-ik\theta}$, equivalently the span of $\cos(k\theta)$ and $\sin(k\theta)$ (Axler–Bourdon–Ramey, pp. 81–82). On $S^2$, the dimension in degree $k$ is $2k+1$ (Taylor, §8.2, (8.2.38), p. 402). The partial sums of the degree projections converge in $L^2$ (Taylor, Proposition 8.2.9, p. 404; Axler–Bourdon–Ramey, [Theorem 5.12 and the direct-sum condition (c), p. 81](https://axler.net/HFT.pdf#page=87)).
- [Harmonic extensions of three axially symmetric quintics on the unit ball](harmonic-extensions-of-three-axially-symmetric-quintics.md)

- [The decaying radial branch of a spherical harmonic](decaying-radial-branch-of-a-spherical-harmonic.md)
- [Poincaré inequality on the round sphere](poincare-inequality-on-the-round-sphere.md)

## Depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique* (2018–2019), [§2.5, pp. 117–125](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=117): Proposition 2.25 for the probability measure, (33) for the spherical Laplacian, Proposition 2.28 and its proof for the polynomial splitting and the dimensions, and Theorem 2.29, the remark after it and its proof for the Hilbert sum and the eigenvalues.
- S. Axler, P. Bourdon and W. Ramey, [*Harmonic Function Theory*, 2nd ed., Ch. 5](https://axler.net/HFT.pdf#page=82), Prop. 5.5 and Thm. 5.7 for the polynomial splitting; Prop. 5.9 and Thm. 5.12 for surface orthogonality and the Hilbert sum.
- M. Taylor, [*Introduction to Lie Groups*, §8.2](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/03/liegp.pdf#page=413), Prop. 8.2.1 and Cor. 8.2.8: the smooth eigenfunctions of each eigenvalue are the restrictions of the harmonic homogeneous polynomials of one degree, and orthonormal bases of these spaces together give an orthonormal basis of $L^2$.
