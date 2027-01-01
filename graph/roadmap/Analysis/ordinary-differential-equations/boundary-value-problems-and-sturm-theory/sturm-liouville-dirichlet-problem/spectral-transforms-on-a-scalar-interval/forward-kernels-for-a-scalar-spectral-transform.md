# Forward kernels for a scalar spectral transform

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with real $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Write $D_{\max}$ for the functions $h\in L^2(I,r\,dx)$ with $h,ph'$ locally absolutely continuous and $\tau h\in L^2(I,r\,dx)$. At a limit-circle end $e$ all solutions are square integrable near $e$ for one, hence every, energy. Choose a real $v_e\in D_{\max}$ with $W_e(v_e,h)\ne0$ for some $h\in D_{\max}$, where $W_e(v,h)$ is the one-sided limit of $v(ph')-(pv')h$. Let $A$ act as $\tau$ on the maximal-domain functions satisfying $W_e(v_e,h)=0$ at each limit-circle end; no test is imposed at a limit-point end. These separated endpoint conditions give a self-adjoint operator (Teschl, Theorem 9.6, p. 223). For a generalized solution the endpoint test is local to that end.

Let $U$ be the unitary spectral map associated to a spectral basis: the cyclic subspaces of its unit vectors $\psi_j$ are mutually orthogonal and span the spatial Hilbert space as a Hilbert direct sum. The channel measure is $\mu_j(B)=\langle\psi_j,P_A(B)\psi_j\rangle$, and $U$ represents $A$ as multiplication by $\lambda$ on the direct sum of the corresponding $L^2(\mathbb R,\mu_j)$. There are measurable kernels $u_j$ for which

$$(Uf)_j(\lambda)=\lim_{c\downarrow a,\ d\uparrow b}\int_c^d u_j(\lambda,x)f(x)r(x)\,dx.$$

For $f\in L^2(I,r\,dx)$ the vector of truncated integrals converges in the spectral direct-sum norm. For $\mu_j$-almost every $\lambda$, $u_j(\lambda,\cdot)$ solves $\tau u=\lambda u$ and satisfies the endpoint conditions of $A$ if imposed. A solution here has $u,pu'$ locally absolutely continuous and satisfies the equation almost everywhere; it need not be square integrable on the whole interval.

## Depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the spectral projections give the scalar measure of each basis vector.

## Proof depends on

- [Operators determined by square-integrable kernels](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): use the kernel and norm correspondence only on localized pieces; the converse needed here is the kernel representation of Hilbert–Schmidt operators (Lemma 6.10).

## Expansion

Attach the kernel of $R_A(z)\mathbf1_{[c,d]}$ for $z\notin\mathbb R$, the Hilbert–Schmidt-to-kernel implication after also restricting the spectral output to a bounded energy window, and the maximal-adjoint and endpoint tests identifying the local kernels as solutions (Lemmas 9.7, 6.10 and 9.13).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=244), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.13, (9.41)–(9.42) and proof, pp. 232–233; spectral bases in §3.1, Lemma 3.4, (3.39)–(3.40), p. 106; differential and boundary conventions §9.1, (9.1)–(9.3), pp. 217–218, and §9.2, (9.19)–(9.20), p. 223. For the endpoint Wronskian and the split into limit-circle and limit-point cases, see (9.5)–(9.7), p. 218, Theorem 9.6, p. 223, and Theorem 9.9, p. 227. On p. 232 the forward-kernel proof localizes the spatial input; the additional bounded output-energy window ensures that multiplication by $\lambda-z$ preserves the Hilbert–Schmidt property. It is a justification of that step, not a second cutoff specified there by the book.
