# A real integrable line potential with negative integral has a bound state

Let $V\in L^1(\mathbb R;\mathbb R)$ and let $H$ on the complex space $L^2(\mathbb R;\mathbb C)$ be the self-adjoint operator of the lower-bounded form

$$h[u]=\int_{\mathbb R}|u'|^2\,dx+\int_{\mathbb R}V|u|^2\,dx,\qquad u\in H^1(\mathbb R).$$

If $\int_{\mathbb R}V(x)\,dx<0$, then $H$ has a negative eigenvalue below its essential spectrum. Here an eigenvalue is a number $E$ with $Hu=Eu$ for some nonzero $u$ in the operator domain. The essential spectrum is the spectrum after removing the isolated eigenvalues of finite multiplicity. The potential need not have one sign.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the conclusion concerns eigenvalues of the self-adjoint operator.
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the form domain uses the square-integrable weak first derivative.
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift the lower-bounded form by a sufficiently large constant times the squared norm to use the nonnegative representation.

## Proof depends on

- [Sobolev embedding into continuous functions vanishing at infinity](../../../function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md): in dimension one this applies to the whole-line form domain.
- [Spectral resolution of a self-adjoint operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): existence of the projection-valued measure of $H$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): choose a real smooth compactly supported $\phi$ equal to one near zero and set $u_R(x)=\phi(x/R)$. The kinetic term is $R^{-1}\|\phi^\prime\|_2^2$, and the potential term tends to $\int V$ by domination by $\|\phi\|_\infty^2|V|$. Thus some nonzero trial vector has strictly negative energy.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): if every projection $P(({-\infty},-\delta])$ for $\delta>0$ were zero, the form would be nonnegative by spectral integration. Fix one such nonzero projection. Since the operator is bounded below, its range has bounded spectral support and lies in the operator domain; every unit vector $v$ in it satisfies $h[v]\le-\delta$. The whole-line Sobolev form estimate gives uniform bounds there for $\|v^\prime\|_2$ and $\|v\|_\infty$.
- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): an infinite-dimensional projection range would contain an orthonormal sequence, which is weakly null. Its restrictions to any bounded interval are weakly null as well: extend the test vector by zero.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): on every bounded interval, the $H^1$ bound makes that sequence precompact in the uniform norm (one-dimensional $p=2>1$). Every uniform subsequential limit must vanish by weak convergence, so the entire sequence tends uniformly to zero there. Thus $\int V|v_j|^2\to0$: outside a large interval use the uniform sup bound and the $L^1$ tail of $V$. This contradicts $h[v_j]\le-\delta$ because the kinetic term is nonnegative. Every such projection therefore has finite rank. The nonzero one supplies a negative eigenvalue; applying finite rank also with cutoff $-\delta/2$ shows it is isolated and has finite multiplicity. No negative point belongs to the essential spectrum.

## Sources

- Hoang, Hundertmark, Richter and Vugalter, [*Quantitative bounds versus existence of weakly coupled bound states for Schrödinger type operators*](https://arxiv.org/abs/1610.09891v2), v2 (22 May 2017), Theorem 3.1, p. 9, for a negative eigenvalue with the one-dimensional quadratic kinetic energy. The integral in this statement is strictly negative, so the potential is nonzero and meets the theorem’s sign condition. See also Theorem 1.1, p. 3, for the relatively form-compact setting, and Remark 1.2(vi), p. 4, for the essential spectrum and the position of the negative eigenvalue.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7, Lemma 9.35, pp. 251–252, for the essential spectrum when the integral of the absolute potential over unit intervals tends to zero at infinity. An integrable potential satisfies this hypothesis.
