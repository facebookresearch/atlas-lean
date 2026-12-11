# Subordinate families of partial Dowling geometries

Let $P=\langle S\mid R\rangle$ be a symmetric triangular presentation. Both $S$ and $R$ are finite. The identity has a generator symbol $e$; for each $s\ne e$ in $S$ there is an inverse symbol $s^{-1}\in S$, with $ss^{-1}e\in R$. Every relator has length three, $eee\in R$, and $R$ is closed under cyclic shifts and under $abc\mapsto c^{-1}b^{-1}a^{-1}$. Relators need not be reduced.

The incidence data for the partial Dowling geometry of $P$ use three basis points $b_1,b_2,b_3$ and three labelled points $s_1,s_2,s_3$ for each $s\in S$. For a rank-three matroid $M$ on these labels, the prescription for its lines (rank-two flats) with at least three points is as follows:

- For each cyclic shift $(i,j,k)$ of $(1,2,3)$, one line consists of $b_i,b_j$ and all the points $s_i$ for $s\in S$.
- For each relator $wvu\in R$ and each such $(i,j,k)$, the three points $u_i,v_j,w_k$ form a line. Together with the three side lines, these are the prescribed lines with at least three points.

For a *subordinate* partial Dowling geometry the same prescription uses the symmetrization of $R\cup X$, where $X$ is a subset of the length-three words on $S$ and letters may repeat. Thus membership of a given matroid $M$ in the subordinate family $\mathcal M_{S,R}$ asks whether its labelled basis and lines are those prescribed by some such choice. The choice $X=\varnothing$ uses the original relators. This describes incidences of matroids, not a claim that every list of additional relators defines a matroid.

## Depends on

- [Finitely presented groups](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Matroids](matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). In [arXiv:2206.03465v3, §3](https://arxiv.org/html/2206.03465v3#S3), see Definition 3.1 (presentation), Definition 3.7 (incidences), Proposition 3.8 (distinguished basis), and Definition 3.10 (additional relators).
