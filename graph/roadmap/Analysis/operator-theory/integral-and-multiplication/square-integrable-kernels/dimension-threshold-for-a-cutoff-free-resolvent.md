# Dimension threshold for a cutoff free resolvent

Let $H_0=-\Delta$ on complex $L^2(\mathbb R^d)$ with domain $H^2(\mathbb R^d)$, $d\ge1$. Fix $\kappa>0$ and a bounded Borel set $\Omega$ of positive Lebesgue measure. The operator

$$
T=\mathbf 1_\Omega(H_0+\kappa^2 I)^{-1}
$$

is compact in every dimension. It is Hilbert–Schmidt exactly when $d\le3$. In those dimensions its squared Hilbert–Schmidt norm is

$$
\|T\|_{\mathrm{HS}}^2=|\Omega|\begin{cases}
1/(4\kappa^3),&d=1,\\
1/(4\pi\kappa^2),&d=2,\\
1/(8\pi\kappa),&d=3.
\end{cases}
$$

The shape of the cutoff set does not enter the norm. This is a cutoff of the output on the whole space, not a resolvent with boundary conditions on $\Omega$.

## Depends on

- [Fourier realization of the negative Laplacian](../free-laplacian/fourier-realization-of-the-negative-laplacian.md): the free resolvent is the Fourier multiplier with symbol $(|\xi|^2+\kappa^2)^{-1}$.
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md): the spatial cutoff is multiplication by $\mathbf 1_\Omega$.
- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): compact operators.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the Hilbert–Schmidt norm.

## Proof depends on

- [Compactness of products of multiplication and Fourier multipliers](../free-laplacian/products-of-position-and-fourier-multipliers.md): compactness in every dimension.
- [Fourier multiplier on its maximal $L^2$ domain](../free-laplacian/fourier-multiplier-on-its-maximal-domain.md): the Fourier transform convention and the multiplier form of the resolvent.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): Hilbert–Schmidt norm of an operator with square-integrable kernel.

## Expansion

- Independence of the Hilbert–Schmidt norm from the orthonormal basis, its invariance under composition with a unitary, and its monotonicity under composition with an orthogonal projection.
- Fourier inversion by the absolutely convergent integral for functions in $L^1\cap L^2$.
- Integration in polar coordinates on $\mathbb R^d$, with the unit-sphere areas $2,2\pi,4\pi$ for $d=1,2,3$.
- The integrals $\int_0^\infty t^{d-1}(1+t^2)^{-2}\,dt=\pi/4,1/2,\pi/4$ for $d=1,2,3$, and divergence of $\int_1^\infty r^{-1}\,dr$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.3, (7.31)–(7.32), printed p. 198, for the domain $H^2(\mathbb R^d)$ of the free Laplacian and its Fourier realization.

The main result is derived here.
