# Higher-order Cheeger inequalities for multiway spectral partitioning

A graph has $k$ small eigenvalues of its normalized Laplacian iff it has $k$ disjoint nonempty vertex sets of small conductance, which need not cover all vertices, with polynomial-in-$k$ loss.

**Theorem (Lee–Oveis Gharan–Trevisan).** Let $G=(V,E,w)$ be a finite weighted graph with positive degrees, normalized Laplacian $\mathcal L=I-D^{-1/2}AD^{-1/2}$ with eigenvalues $0=\lambda_1\le\lambda_2\le\cdots\le\lambda_n\le2$, and conductance $\phi(S)=w(S,V\setminus S)/\operatorname{vol}(S)$ for nonempty $S$. For $1\le k\le n$ let the $k$-way expansion be

$$
\rho_G(k)=\min_{S_1,\dots,S_k}\ \max_{1\le i\le k}\phi(S_i),
$$

the minimum over $k$ nonempty pairwise disjoint subsets. Then

$$
\frac{\lambda_k}{2}\le\rho_G(k)\le C\,k^2\sqrt{\lambda_k}
$$

for a universal constant $C$, and such sets can be found in polynomial time from the bottom $k$ eigenvectors. They can be completed to a partition of $V$ into $k$ sets whose conductances are at most $k$ times the largest conductance of the given sets: add all remaining vertices to a set of largest volume; the weight of its new boundary is at most the total weight of the boundaries of the other sets. Moreover, if $G$ is $d$-regular, then for every $2\le k\le n$ there is a set of at most $2n/k$ vertices with conductance $O(\sqrt{\lambda_k\log k})$, which is tight up to constants.

## Expansion

Prove the lower bound by building $k$ disjointly supported test vectors from the sets and applying the variational characterization of $\lambda_k$. For the upper bound, embed vertices by the bottom $k$ eigenvectors, normalized radially, and show the embedding spreads mass over the sphere; partition the sphere by random projection into regions of small diameter, smooth the indicator functions into disjointly supported Lipschitz functions, and apply a Cheeger sweep to each.

## Depends on

- [Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)

## Proof depends on

- [Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)

## Sources

- J. R. Lee, S. Oveis Gharan and L. Trevisan, *Multiway spectral partitioning and higher-order Cheeger inequalities*, Journal of the ACM 61(6) (2014), main theorems. <https://doi.org/10.1145/2665063>
