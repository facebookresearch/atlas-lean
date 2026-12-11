# Sign of the slope on a real band

Let $E$ be real with $|\Delta(E)|\le1$ and $b=s(E,\ell)\ne0$. Write $u$ for either multiplier solution with $u(E,0)=1$, namely $u=c+[(\rho-a)/b]s$ for a root $\rho$ of $\rho^2-2\Delta(E)\rho+1=0$. Then

$$\dot\Delta(E)=-\frac{b}{2}\int_0^\ell |u(E,x)|^2r(x)\,dx.$$

The integral is positive, so the sign of $\dot\Delta(E)$ is opposite to that of $s(E,\ell)$. In particular the derivative cannot vanish when $|\Delta(E)|<1$.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Two integral formulas for the discriminant slope](two-integral-formulas-for-the-discriminant-slope.md): the two roots are conjugate on the band; the real initial solutions give conjugate normalized modes, including the coincident-root case.
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Complex eigenvalues of a planar matrix with negative discriminant](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/spectrum-eq-conj-pair.md): when $|\Delta(E)|<1$ the real one-period matrix has determinant one and a pair of nonreal conjugate multipliers.
- [Planar linearization: eigenvalues of a triangular matrix](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-of-triangular.md): if $b=0$ the multipliers are real diagonal entries, ruling this out in the strict band.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=189), AMS Graduate Studies in Mathematics 140, §5.6, Lemma 5.27, p. 176, and Corollary 5.31, p. 178, (5.125) and its conjugacy argument.
