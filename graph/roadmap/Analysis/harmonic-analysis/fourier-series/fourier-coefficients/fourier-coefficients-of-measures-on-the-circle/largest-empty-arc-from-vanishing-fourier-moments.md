# The largest empty arc for a positive circle measure with vanishing Fourier moments

Let $N\ge2$, and let $\mu$ be a nonzero finite positive measure on the unit circle such that $\int z^k\,d\mu(z)=0$ for $1\le k<N$. Every open arc of angular length greater than $2\pi/N$ has positive mass. A mass-zero open arc of length exactly $2\pi/N$ exists if and only if $\mu$ is a positive multiple of uniform counting measure on the vertices of a rotated regular $N$-gon.

Consequently, suppose $H$ is self-adjoint on a separable complex Hilbert space, with projection-valued measure $P_H$, and $v$ is a unit vector whose scalar spectral measure $\nu(S)=\langle v,P_H(S)v\rangle$ is supported on $[a,b]$, that is, $\nu(\mathbb R\setminus[a,b])=0$. If $v,e^{-i\tau H}v,\ldots,e^{-i(N-1)\tau H}v$ are pairwise orthogonal for a time step $\tau>0$, then

$$
 (b-a)\tau\ \ge\ 2\pi\big(1-1/N\big).
$$

Equality holds exactly when $\nu=\frac1N\sum_{j=0}^{N-1}\delta_{a+2\pi j/(N\tau)}$ and $a+2\pi(N-1)/(N\tau)=b$. These conditions concern the occupied spectrum of $v$, not all of $H$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

A good expansion links:

- The critical-arc lemma: a positive circle measure with $\int z^k\,d\mu=0$ for $1\le k<N$ and a mass-zero open arc of length $2\pi/N$ is uniform on the regular $N$-gon at that arc's endpoints, via a nonnegative trigonometric polynomial of degree $N-1$ vanishing at the vertices (no page yet).
- The translation of pairwise orthogonality of $v,e^{-i\tau H}v,\ldots,e^{-i(N-1)\tau H}v$ into vanishing moments of the image of $\nu$ under $\lambda\mapsto e^{-i\tau\lambda}$ on the circle (no page yet).
- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.11)–(5.12), printed p. 150, for the conventions of the time evolution $e^{-itH}$ and of the spectral measures of vectors used in the statement. The main result is derived here.
