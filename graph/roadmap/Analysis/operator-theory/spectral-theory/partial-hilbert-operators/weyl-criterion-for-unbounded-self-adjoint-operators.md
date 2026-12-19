# Weyl’s criterion for the essential spectrum of a self-adjoint operator

**Lemma (Teschl, Lemma 6.17).** Let $T$ be a self-adjoint operator with domain $D(T)$ on a separable complex Hilbert space $H$; $T$ need not be bounded. Write $\sigma_{\mathrm{ess}}(T)$ for its spectrum with the isolated eigenvalues of finite multiplicity removed. For $\lambda\in\mathbb R$, membership in $\sigma_{\mathrm{ess}}(T)$ is equivalent to the existence of a sequence $(u_n)$ in $D(T)$ such that $\|u_n\|=1$, $u_n$ converges weakly to zero, and $\|(T-\lambda I)u_n\|\to 0$, where $I$ is the identity on $H$. Such a sequence is called a singular Weyl sequence. When one exists, it can be chosen orthonormal.

## Proof

The approximate eigenvector condition places $\lambda$ in the spectrum. If $\lambda$ were isolated and of finite multiplicity, then for sufficiently small $\varepsilon>0$ the spectral projection $P$ of $T$ onto $(\lambda-\varepsilon,\lambda+\varepsilon)$ would have finite rank. Weak convergence gives $\|Pu_n\|\to 0$. But the spectral theorem gives

$$\|(I-P)u_n\|\leq \varepsilon^{-1}\|(T-\lambda I)u_n\|,$$

so $\|Pu_n\|\to 1$, a contradiction.

Conversely, let $\lambda\in\sigma_{\mathrm{ess}}(T)$. If $\lambda$ is isolated in the full spectrum $\sigma(T)$, it is an eigenvalue of $T$. Its eigenspace must be infinite-dimensional, since an isolated eigenvalue of finite multiplicity is excluded from the essential spectrum. Choose an orthonormal sequence in this eigenspace; it is weakly null and has zero residuals. If $\lambda$ is not isolated in $\sigma(T)$, infinitely many of the disjoint bands $1/(k+1)<|t-\lambda|\leq 1/k$, for positive integers $k$ and real spectral variable $t$, have nonzero spectral projections. Choose one unit vector from each such range in increasing order of $k$. The bands are bounded, so the vectors lie in $D(T)$, with residual norms at most $1/k$. The disjoint bands make the vectors orthonormal and hence weakly null.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): the multiplicity of an eigenvalue is the dimension of its eigenspace.

## Related topics

- [Singular sequences and the essential spectrum](../spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): the bounded self-adjoint formulation also includes the Calkin spectrum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=182), second edition, AMS Graduate Studies in Mathematics 157, §6.4, essential-spectrum definition and (6.29)–(6.30), p. 170; Lemma 6.17 and proof, pp. 170–171.
