# Zero-trace subsequence for a fixed Robin eigenmode

**Lemma (Ivrii, §13.1.3, proof of Theorem 13.1.6(iii), p. 362).** Let $\Omega\subset\mathbb{R}^d$ be a bounded smooth domain, and fix a Dirichlet portion $D\subseteq\partial\Omega$. For each constant $\alpha>0$, consider the mixed Dirichlet–Robin negative Laplacian $-\Delta$ with energy form

$$Q_{\alpha,D}(w)=\int_\Omega |\nabla w|^2\,dx+\alpha\int_{\partial\Omega\setminus D}|\operatorname{Tr}w|^2\,d\sigma$$

on functions $w\in H^1(\Omega)$ whose Sobolev trace $\operatorname{Tr}w$ vanishes on $D$, where $d\sigma$ is surface measure. Fix an index $j\ge 1$ and write $\lambda_j(\alpha,D)$ for the $j$-th mixed eigenvalue, in nondecreasing order with multiplicity. Suppose $\lambda_j(\alpha,D)\le M$ for every $\alpha>0$, where $M\in\mathbb{R}$ is independent of $\alpha$. For each $\alpha>0$, choose an $L^2(\Omega)$-normalized eigenfunction $u_j(\alpha)$ for $\lambda_j(\alpha,D)$. Let $(\alpha_n)_{n\ge1}$ be any sequence of positive numbers with $\alpha_n\to+\infty$. There is a subsequence $(\alpha_{n_m})$ along which $u_j(\alpha_{n_m})$ converges weakly in $H^1(\Omega)$ and strongly in $L^2(\Omega)$ to a function $v\in H^1(\Omega)$ with $\operatorname{Tr}v=0$ on $\partial\Omega$. This limit satisfies

$$\|v\|_{L^2(\Omega)}=1,\qquad \int_\Omega |\nabla v|^2\,dx\le M.$$

For the given sequence, the total energy of each normalized mode $u_j(\alpha_n)$ is $\lambda_j(\alpha_n,D)\le M$. The boundary term is nonnegative, so the gradient energy is at most $M$. Together with normalization this bounds the sequence in $H^1(\Omega)$. First take a weakly convergent subsequence in $H^1(\Omega)$, then a further subsequence converging strongly in $L^2(\Omega)$; the continuous embedding identifies the two limits. Strong convergence preserves the normalization. The boundary trace estimate makes the trace norms tend to zero as $\alpha_{n_m}\to+\infty$. The bounded trace operator also sends weak convergence in $H^1(\Omega)$ to weak convergence in $L^2(\partial\Omega)$, so $\operatorname{Tr}v=0$. Weak lower semicontinuity passes the gradient energy bound to $v$.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)

## Proof depends on

- [Boundary trace bound for a normalized Robin eigenmode](boundary-trace-bound-for-a-normalized-robin-eigenmode.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §13.1.3, proof of Theorem 13.1.6(iii), p. 362](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372), University of Toronto APM346. The proof extracts one normalized zero-trace limit and bounds its gradient energy. Theorems 13.1.1 and 13.1.3(ii)–(iii), p. 360, give the compactness and trace estimates used along the given sequence. Section 13.1.1, equations (13.1.1)–(13.1.5), p. 359, specifies the energy and boundary data.
