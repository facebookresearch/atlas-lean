# Forward kernels for a scalar spectral transform

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with real $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A$ be a self-adjoint realization in $L^2(I,r\,dx)$ with separated endpoint conditions (a boundary condition at each limit-circle end, none at a limit-point end). Suppose $U$ is a unitary spectral representation of $A$ as multiplication by $\lambda$ in a direct sum of $L^2(\mathbb R,\mu_j)$ from a spectral basis. There are measurable kernels $u_j$ for which

$$(Uf)_j(\lambda)=\lim_{c\downarrow a,\ d\uparrow b}\int_c^d u_j(\lambda,x)f(x)r(x)\,dx.$$

For $f\in L^2(I,r\,dx)$ the vector of truncated integrals converges in the spectral direct-sum norm. For $\mu_j$-almost every $\lambda$, $u_j(\lambda,\cdot)$ solves $\tau u=\lambda u$ and satisfies the endpoint conditions of $A$ if imposed. A solution here has $u,pu'$ locally absolutely continuous and satisfies the equation almost everywhere; it need not be square integrable on the whole interval.

## Depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../separable-unbounded-spectral-multiplication.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): use the kernel and norm correspondence only on localized pieces; the separate Hilbert–Schmidt-to-kernel implication is held.

## Expansion

Attach the localized resolvent kernel and the Hilbert–Schmidt kernel representation used in Lemma 9.13 (pp. 232–233; Lemmas 9.7 and 6.10), and the maximal-adjoint and endpoint testing that identify each generalized eigenfunction. The multiplier $\lambda-z$ is bounded only after a bounded energy cutoff.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=244), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.13, (9.41)–(9.42) and proof, pp. 232–233; spectral bases in §3.1, Lemma 3.4, (3.39)–(3.40), p. 106; differential and boundary conventions §9.1, (9.1)–(9.3), pp. 217–218, and §9.2, (9.19)–(9.20), p. 223.
