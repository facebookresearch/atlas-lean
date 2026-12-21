# Dirichlet compactness on a domain of finite volume

Let $\Omega\subset\mathbb R^d$, $d\ge1$, be a domain of finite Lebesgue volume. Suppose $u_j\in H^1_0(\Omega)$ and $\sup_j\|\nabla u_j\|_{L^2(\Omega)}<\infty$. Then there are a subsequence $u_{j_k}$ and a function $u\in L^2(\Omega)$ with weak gradient in $L^2(\Omega)$ such that

$$\lim_{k\to\infty}\|u_{j_k}-u\|_{L^2(\Omega)}=0.$$

The homogeneous Dirichlet condition is on the whole boundary, in the sense of approximation by smooth compactly supported functions. The domain need not be bounded or have smooth boundary; no separate $L^2$ bound on the sequence is assumed.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md): take $k=1$, $p=2$. Zero extension takes approximating compactly supported smooth functions to whole-space functions with unchanged $H^1$ norms and hence extends to their closure.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm of convergence is the square-integral norm for volume, not the gradient norm.
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): test each spatial derivative against compactly supported smooth functions in the domain.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): for the zero extension $v$ use cyclic frequency $\xi$. Integration by parts on smooth approximants and Plancherel give $\int 4\pi^2|\xi|^2|\widehat v|^2=\|\nabla v\|_2^2$. Also $|\widehat v|\le |\Omega|^{1/2}\|v\|_2$. Choose $r>0$ with $|B_r|\,|\Omega|<1/2$: the squared mass below $r$ is absorbed into the left side of Plancherel, and the remaining mass is bounded by $(2\pi r)^{-2}\|\nabla v\|_2^2$.
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the transform restricted to $B_R$ has kernel $e^{-2\pi i x\cdot\xi}$ on $B_R\times\Omega$, of squared integral $|B_R|\,|\Omega|$. Its image of the now bounded sequence is precompact. The Fourier tails have norm at most $(2\pi R)^{-1}\sup_j\|\nabla u_j\|_2$, so the full sequence is totally bounded in $L^2$.
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md): for the strong limit, integration by parts in the approximating sequence bounds $|\int_\Omega u\,\partial_i\phi|$ by $\sup_j\|\nabla u_j\|_2\|\phi\|_2$ on tests. Extending this functional to their $L^2$ closure and applying Riesz supplies the weak derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=370), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, Theorem 13.1.2, p. 360; [Remark 13.1.2, p. 361](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=371), on relaxing boundedness and smoothness in the fully Dirichlet case. The theorem is quoted as a compactness input, not proved there. The frequency-cutoff verification here is independent.
