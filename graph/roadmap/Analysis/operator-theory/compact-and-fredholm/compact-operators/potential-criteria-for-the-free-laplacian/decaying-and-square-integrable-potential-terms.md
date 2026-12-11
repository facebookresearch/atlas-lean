# Decaying and square-integrable potential terms

Let $H_0=-\Delta$ on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, with domain $H^2(\mathbb R^n)$. Suppose the real potential $V$ is bounded Borel and vanishes at infinity when $n>3$. When $n\le3$, allow $V=V_1+V_2$ with $V_1$ bounded Borel and vanishing at infinity and $V_2\in L^2(\mathbb R^n)$. Vanishing at infinity here is a tail bound and does not require continuity. Multiplication by $V$ is relatively compact with respect to $H_0$: its domain contains $H^2$ and $V(H_0-zI)^{-1}$ is compact for every nonreal $z$. The operator sum $H=H_0+V$ on $H^2(\mathbb R^n)$ is self-adjoint and bounded from below, and

$$\sigma_{\mathrm{ess}}(H)=[0,\infty).$$

Here the essential spectrum omits isolated eigenvalues of finite multiplicity. Smooth compactly supported functions form a core, meaning they are dense in the operator domain in the graph norm of $H$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Supremum estimate on the low-dimensional Laplacian domain](supremum-estimate-on-the-low-dimensional-laplacian-domain.md): in dimensions at most three each vector in the free domain is bounded, so its product with the square-integrable part of the potential is square integrable.
- [Operators determined by square-integrable kernels](../../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): in the mixed space/momentum representation the product kernel is proportional to $V_2(x)e^{ix\cdot p}(|p|^2-z)^{-1}$. Both scalar factors are in $L^2$ for the low-dimensional case, giving a compact operator. For the bounded decaying part instead truncate both factors in their own variables first. For $u=(H_0-zI)^{-1}f\in H^2$, apply the weak-Laplacian Fourier identity used in the preceding lemma to $(H_0-zI)u=f$. This gives $(|p|^2-z)\widehat u(p)=\widehat f(p)$; division is valid for nonreal $z$.
- [Compact Operator eq topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/compact-operator-eq-topological-closure.md): bounded, compactly supported spatial and momentum factors give square-integrable kernels in every dimension. The truncated products converge in operator norm since both original factors vanish at infinity, so their limit is compact.
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the bounded part acts on all square-integrable functions, and the multiplier error after a cutoff is bounded in operator norm by the supremum of the removed tail.

## Expansion

Attach the unbounded perturbation results: relative compactness gives relative bound zero (Lemma 6.22, p. 173); Kato–Rellich and the free core give self-adjointness, lower semiboundedness and the core (Theorem 6.4, p. 159; Lemma 7.19, p. 199); Weyl’s resolvent theorem preserves the free essential spectrum (Theorem 6.19, pp. 171–172; Theorem 7.17, p. 198).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.1, Theorem 10.2 and (10.3)–(10.4), p. 258; the multiplier products used in the proof are Lemma 7.21, (7.45), pp. 200–201. See Theorem 7.17, p. 198, and Lemma 7.19, p. 199, for the free spectrum and core.
