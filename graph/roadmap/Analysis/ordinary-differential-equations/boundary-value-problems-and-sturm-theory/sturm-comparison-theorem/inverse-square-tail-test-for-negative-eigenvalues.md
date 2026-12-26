# An inverse-square tail test for the number of negative eigenvalues

Let $q$ be a real, locally integrable potential on the line with uniformly bounded absolute mass on unit intervals:

$$\sup_{j\in\mathbb Z}\int_j^{j+1}|q(x)|\,dx<\infty.$$

Let $H$ be the self-adjoint Schrödinger operator on $L^2(\mathbb R)$ associated with the form $\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. Suppose the bottom of its essential spectrum is zero; the essential spectrum here excludes the isolated eigenvalues of finite multiplicity.

- If $\displaystyle\liminf_{|x|\to\infty}x^2q(x)>-\tfrac14$, then $H$ has only finitely many negative eigenvalues.
- If $\displaystyle\limsup_{|x|\to\infty}x^2q(x)<-\tfrac14$, then $H$ has infinitely many negative eigenvalues.

The limits concern both ends of the line. Neither implication decides the critical case $x^2q(x)\to-1/4$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^1(\mathbb R)$ uses the function and its first weak derivative in $L^2$, applied to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the Hamiltonian is a densely defined self-adjoint operator.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): unit-interval mass is the Lebesgue integral of the absolute value of the potential.
- [Spectrum and eigenvalues of a closed operator](../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the eigenvalues and the spectrum of $H$, from which the essential spectrum removes the isolated eigenvalues of finite multiplicity.
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the representation theorem applies to the nonnegative closed form after a scalar shift; subtracting that shift gives the semibounded Hamiltonian.

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): for the Euler comparison potential $\mu/x^2$, setting $x=e^s$, $u(x)=\sqrt{x}\,v(s)$ gives the constant-coefficient equation $v\!\,^{\prime\prime}=(\mu+1/4)v$. Uniqueness for its two-dimensional first-order system identifies the two independent model solutions with a fundamental system.
- [Zero count for a whole-line bound state](whole-line-eigenfunction-nodes-and-weyl-zeros/zero-count-for-a-whole-line-bound-state.md)
- [Spectral rank below the energy of a Weyl solution](whole-line-eigenfunction-nodes-and-weyl-zeros/spectral-rank-below-the-energy-of-a-weyl-solution.md)
- [Oscillation of the inverse-square model](../../../asymptotic-analysis/oscillation-of-half-line-differential-equations/oscillation-of-the-inverse-square-model.md)

## Expansion

Attach the unit-cell form estimate (Lemma 9.33, (9.121), pp. 250–251); Sturm's comparison theorem (Theorem 9.39, p. 253) and Kneser's criterion (Theorem 9.42, (9.128)–(9.129), pp. 254–255), applied at each end of the line; and the correspondence between oscillation at energy zero and infinitely many spectral points below zero (the paragraph before Theorem 9.42, p. 254).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7, Corollary 9.43, (9.130)–(9.131), p. 255. For the unit-cell form bound see Lemma 9.33, (9.121), pp. 250–251; for oscillation at energy zero see the paragraph before Theorem 9.42, (9.128)–(9.129) and its Euler comparison, pp. 254–255.
