# Eigenvalue signs and possible scaling degrees of relatively bounded potentials

On $L^2(\mathbb R^n)$, $n\ge1$, put $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$ and $(U_s v)(x)=e^{-ns/2}v(e^{-s}x)$. Let $V$ be symmetric on $D(H_0)$ and suppose $\|Vv\|\le c\|H_0v\|+d\|v\|$ there for finite $c,d\ge0$. Assume $U_{-s}VU_s=e^{-\alpha s}V$ on this domain for all $s\in\mathbb R$, with real $\alpha\ne0$. For $H=H_0+V$ on $D(H_0)$, a normalized eigenvector $H\psi=E\psi$ satisfies

$$
2T+\alpha W=0,\qquad E=(1-2/\alpha)T,\qquad T=\langle\psi,H_0\psi\rangle>0,\quad W=\langle\psi,V\psi\rangle.
$$

Thus every eigenvalue is negative when $0<\alpha<2$, and only zero can be an eigenvalue when $\alpha=2$. When $\alpha<0$ or $\alpha>2$ the hypotheses actually force $V=0$ on $D(H_0)$, so there are no eigenvalues in those cases. These are restrictions on possible eigenvalues, not assertions that any exist.

## Depends on

- [Normalized spatial dilation](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/normalized-spatial-dilation.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Symmetric operator](../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Fourier realization of the negative Laplacian](../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Strongly Continuous Unitary Representation](../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fourier realization of the negative Laplacian](../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)

## Expansion

A good expansion links:

- Unitarity of the Fourier transform on $L^2(\mathbb R^n)$ with phase $e^{-ix\cdot\xi}$ and factor $(2\pi)^{-n/2}$, and its agreement with the Fourier integral on $L^1\cap L^2$.
- The Fourier transform of a dilation on $\mathbb R^n$ in that normalization: $\widehat{U_sv}(\xi)=e^{ns/2}\widehat v(e^s\xi)$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the strong continuity of $s\mapsto U_s$.
- Scaling of Lebesgue measure on balls of $\mathbb R^n$, $m(B(0,r))=r^n\,m(B(0,1))$, so that spheres are null sets.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=273), AMS Graduate Studies in Mathematics 157 (2014), §10.2, (10.8)–(10.13) and Theorem 10.4, p. 259, and Problem 10.1, printed p. 261: the dilation group $U_s$ and the scaling hypothesis $U_{-s}VU_s=e^{-\alpha s}V$ on the potential (Theorem 10.4 takes $\alpha=1$; Problem 10.1 allows any real $\alpha\ne0$).

The main result is derived here.
