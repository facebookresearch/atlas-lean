# Boundary trace bound for a normalized Robin eigenmode

**Lemma (Ivrii, §13.1.3, proof of Theorem 13.1.6(iii), p. 362).** Let $\Omega\subset\mathbb{R}^d$ be a bounded smooth domain, and fix a Dirichlet portion $D\subseteq\partial\Omega$. For a constant $\alpha>0$, consider the mixed Dirichlet–Robin negative Laplacian $-\Delta$ with energy form

$$Q_{\alpha,D}(w)=\int_\Omega |\nabla w|^2\,dx+\alpha\int_{\partial\Omega\setminus D}|\operatorname{Tr}w|^2\,d\sigma$$

on functions $w\in H^1(\Omega)$ whose Sobolev trace $\operatorname{Tr}w$ vanishes on $D$, where $d\sigma$ is surface measure. For an index $j\ge 1$, let $u$ be an $L^2(\Omega)$-normalized eigenfunction for the $j$-th mixed eigenvalue $\lambda_j(\alpha,D)$, and let $\lambda_{D,j}(\Omega)$ be the $j$-th eigenvalue of $-\Delta$ with Dirichlet conditions on the entire boundary. Both eigenvalue lists are ordered nondecreasingly with multiplicity. Then

$$\alpha\|\operatorname{Tr}u\|_{L^2(\partial\Omega)}^2\le\lambda_{D,j}(\Omega).$$

The trace vanishes on $D$, so the left-hand side is the boundary term in $Q_{\alpha,D}(u)$. The gradient term is nonnegative, and the total energy of the normalized mode is $\lambda_j(\alpha,D)$. The comparison with the full Dirichlet problem bounds that eigenvalue by $\lambda_{D,j}(\Omega)$.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)

## Proof depends on

- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §13.1.3, proof of Theorem 13.1.6(iii), p. 362](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372), University of Toronto APM346. The proof gives the bound on the boundary penalty; §13.1.1, equations (13.1.1)–(13.1.5), p. 359, gives the normalization, energy form, and mixed boundary problem.
