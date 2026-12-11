# Subordinate families of partial Dowling geometries

Let $P=\langle S\mid R\rangle$ be a symmetric triangular presentation. Both $S$ and $R$ are finite. The identity has a generator symbol $e$; for each $s\ne e$ in $S$ there is an inverse symbol $s^{-1}\in S$, with $ss^{-1}e\in R$. Every relator has length three, $eee\in R$, and $R$ is closed under cyclic shifts and under $abc\mapsto c^{-1}b^{-1}a^{-1}$. Relators need not be reduced.

In Definition 3.10, Kühne and Yashfe let $T$ be the set of all length-three words on $S$, with repetitions allowed. For each $X\subseteq T$ they symmetrize $R\cup X$ and denote the associated partial Dowling geometry by $M_X$. Their notation for the subordinate family is

$$
\mathcal M_{S,R}=\{M_X\mid X\subseteq T\}.
$$

For a subordinate partial Dowling geometry $M_X$, Definition 3.7 describes the following incidences. Its ground set consists of the three basis points $b_1,b_2,b_3$ and three labelled points $s_1,s_2,s_3$ for each $s\in S$.

- For each cyclic shift $(i,j,k)$ of $(1,2,3)$, the line through $b_i,b_j$ consists of these two points and all the points $s_i$ for $s\in S$.
- For each relator $wvu$ in the symmetrized $R\cup X$ and each such $(i,j,k)$, the three points $u_i,v_j,w_k$ form a rank-two flat.

## Depends on

- [Finitely presented groups](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Matroids](matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). In [arXiv:2206.03465v3, §3](https://arxiv.org/html/2206.03465v3#S3), see Definition 3.1 (presentation), Definition 3.7 (incidences), Proposition 3.8 (distinguished basis), and Definition 3.10 (additional relators).
