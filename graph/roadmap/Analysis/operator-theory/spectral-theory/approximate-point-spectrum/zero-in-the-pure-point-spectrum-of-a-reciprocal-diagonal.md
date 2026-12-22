# Zero in the pure point spectrum of a reciprocal diagonal

On $H=\ell^2(\{1,2,\ldots\};\mathbb C)$ let $(Ax)_n=x_n/n$. The real bounded diagonal makes $A$ self-adjoint. Let $H_{\rm ac},H_{\rm sc},H_{\rm pp}$ consist of the vectors whose scalar spectral measures are absolutely continuous or singular continuous relative to Lebesgue measure, or pure point, respectively. For each type its component spectrum is the spectrum of the restriction to that reducing subspace. Write $\sigma_{\rm p}(A)$ for the set of eigenvalues, and $\sigma_{\rm ac}(A)$, $\sigma_{\rm sc}(A)$, $\sigma_{\rm pp}(A)$ for the three component spectra. Then

$$\sigma_{\rm p}(A)=\{1/n:n\ge1\},\qquad \sigma(A)=\sigma_{\rm pp}(A)=\{0\}\cup\{1/n:n\ge1\}.$$

Moreover $\sigma_{\rm ac}(A)=\sigma_{\rm sc}(A)=\emptyset$. In particular, zero belongs to $\sigma_{\rm pp}(A)$ without being an eigenvalue.

## Depends on

- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md): the three subspaces.
- [Orthogonal decomposition by spectral type](../spectrum-of-self-adjoint-operators/orthogonal-decomposition-by-spectral-type.md): each subspace reduces $A$, so the three restrictions are defined.
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Scalar spectral measure of a vector](../spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the measures that define the three subspaces.
- [Diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md): the coefficients are bounded by one.
- [Self-adjoint diagonal operators on $\ell^2$](../../integral-and-multiplication/diagonal-operators/is-self-adjoint-diagonal-clm-iff.md): the reciprocal coefficients are real.

## Proof depends on

- [Diagonal operators on standard basis vectors](../../integral-and-multiplication/diagonal-operators/diagonal-clm-single.md): the coordinate unit vectors $e_n$ are a complete orthonormal eigenbasis. Thus the pure point subspace is all of $H$ and there is no continuous spectral subspace.
- [Coordinates of a diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md): an eigenvector $x$ satisfies $(1/n-z)x_n=0$ for every $n$. It must have a nonzero coordinate, so $z$ must be one of the reciprocals. In particular the kernel of $A$ is trivial.
- [Spectrum of a diagonal operator](../../integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md): the coefficient set has only one additional closure point, zero. Equivalently, away from this closed set the reciprocal coefficients $(1/n-z)^{-1}=n/(1-nz)$ are uniformly bounded. At zero the inverse on the range would send $e_n$ to $n e_n$, so it cannot be bounded.
- [Approximate eigenvalue of an operator](is-approximate-eigenvalue.md): although no nonzero vector is killed by $A$, the unit vectors $e_n$ have residual norms $\|Ae_n\|=1/n\to0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=127), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.2, (3.75)–(3.78) and the reciprocal-diagonal example immediately after (3.78), p. 115; the convention that the component spectra are spectra of restrictions is (3.88), p. 119. The subspaces are defined in (3.86), p. 118.
