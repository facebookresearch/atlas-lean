# Klyachko's pure-state $N$-representability theorem (generalized Pauli constraints)

The ordered spectra of one-particle reduced density matrices of pure $N$-fermion states in a $d$-dimensional one-particle space form a convex polytope, cut out by finitely many linear inequalities, the generalized Pauli constraints, which strengthen $0\le\lambda_i\le1$.

Setting. Let $1\le N\le d$, $\mathfrak h=\mathbb C^d$, and for a unit vector $\Psi\in\bigwedge^N\mathfrak h$ let $\gamma_\Psi$ be its one-particle reduced density matrix, normalized by $\operatorname{tr}\gamma_\Psi=N$ (as in Coleman's theorem, with $\Gamma=|\Psi\rangle\langle\Psi|$). Write $\lambda^\downarrow(\gamma)=(\lambda_1\ge\dots\ge\lambda_d)$ for the eigenvalues in decreasing order, and

$$\Sigma_{N,d}=\big\{\lambda^\downarrow(\gamma_\Psi):\Psi\in\textstyle\bigwedge^N\mathbb C^d,\ \|\Psi\|=1\big\}\subset\mathbb R^d.$$

Theorem.

1. $\Sigma_{N,d}$ is a convex polytope: there are finitely many $(\kappa,c)\in\mathbb Z^d\times\mathbb Z$ such that a decreasing vector $\lambda$ lies in $\Sigma_{N,d}$ if and only if $\sum_i\lambda_i=N$ and $\sum_i\kappa_i\lambda_i\ge c$ for each of them.
2. A Hermitian $\gamma$ on $\mathfrak h$ is the 1-RDM of a pure $N$-fermion state if and only if $\lambda^\downarrow(\gamma)\in\Sigma_{N,d}$.
3. (Borland–Dennis case.) For $N=3$, $d=6$, a decreasing $\lambda$ with $\sum_i\lambda_i=3$ lies in $\Sigma_{3,6}$ if and only if

$$\lambda_1+\lambda_6=\lambda_2+\lambda_5=\lambda_3+\lambda_4=1\quad\text{and}\quad\lambda_4\le\lambda_5+\lambda_6.$$

## Context

Research. Part 1 is an instance of the convexity of moment polytopes for the action of $U(d)$ on the projective space of $\bigwedge^N\mathbb C^d$; Altunbulak and Klyachko described the inequalities and computed them explicitly for $d\le10$. Mixed states give the larger Coleman polytope $0\le\lambda_i\le1$. Physically, near-saturation ("pinning") of these constraints is studied in natural-orbital analyses of correlated wavefunctions.

## Depends on

- [Coleman's ensemble $N$-representability theorem for 1-RDMs](coleman-ensemble-n-representability-theorem.md)

## Proof depends on

- [Coleman's ensemble $N$-representability theorem for 1-RDMs](coleman-ensemble-n-representability-theorem.md)

## Expansion

Part 2 follows from unitary covariance: $\gamma_{U^{\otimes N}\Psi}=U\gamma_\Psi U^*$ for $U\in U(d)$, so pure representability depends only on the spectrum. For part 1, identify $\Psi\mapsto\gamma_\Psi$ with the moment map of the $U(d)$ action on $\mathbb P(\bigwedge^N\mathbb C^d)$, up to an affine identification of the Lie algebra; Kirwan's convexity theorem shows the intersection of its image with the positive Weyl chamber is a convex polytope. The facets are computed via Klyachko's criterion in terms of Schubert calculus on flag varieties: an inequality $\sum\kappa_i\lambda_i\ge c$ holds on $\Sigma_{N,d}$ iff a corresponding intersection number of Schubert cycles is nonzero. Part 3 is the output of this facet computation for $(N,d)=(3,6)$, where the three equalities say that $\Sigma_{3,6}$ is a polytope of positive codimension in the hyperplane $\sum_i\lambda_i=3$. Missing prerequisites: moment maps and Kirwan convexity for compact group actions on projective varieties, and Schubert calculus on flag manifolds.

## Sources

- Murat Altunbulak and Alexander Klyachko, *The Pauli Principle Revisited*, Communications in Mathematical Physics 282 (2008), no. 2, 287–322. <https://doi.org/10.1007/s00220-008-0552-z>
