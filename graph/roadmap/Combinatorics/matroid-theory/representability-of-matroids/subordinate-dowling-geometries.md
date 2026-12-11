# Subordinate families of partial Dowling geometries

A triangular group relation can be recorded by three collinear points in a rank-three matroid. Adding further triangular relations gives a finite family of such matroids.

Let $P=\langle S\mid R\rangle$ be a *symmetric triangular presentation*. Both $S$ and $R$ are finite, $S$ contains a symbol $e$ for the identity, and each $s\ne e$ in $S$ has an inverse symbol $s^{-1}\in S$ with $ss^{-1}e\in R$. Every relator has length three; $R$ contains $eee$ and is closed under cyclic shifts and under $abc\mapsto c^{-1}b^{-1}a^{-1}$. Relators need not be reduced.

The *partial Dowling geometry* of $P$ has basis $b_1,b_2,b_3$ and three further points $s_1,s_2,s_3$ for each generator symbol $s\in S$. Its lines with at least three points are specified as follows:

- For each cyclic shift $(i,j,k)$ of $(1,2,3)$, one line consists of $b_i,b_j$ and all the points $s_i$ for $s\in S$.
- For each relator $wvu\in R$ and each such $(i,j,k)$, the three points $u_i,v_j,w_k$ form a line.

The family $\mathcal M_{S,R}$ *subordinate* to $P$ is obtained by letting $X$ range over all subsets of the length-three words on $S$ (letters may repeat). For each $X$, adjoin its words as relators, close the relators under cyclic shifts and inversion, and take the partial Dowling geometry of the resulting presentation. The choice $X=\varnothing$ gives the original geometry. For each choice, the presentation with the extra relators defines a quotient of the original group.

## Depends on

- [Finitely presented groups](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Matroids](matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). In [arXiv:2206.03465v3, §3](https://arxiv.org/html/2206.03465v3#S3), see Definitions 3.1, 3.7 and 3.10, Proposition 3.8 and Remark 3.11.
