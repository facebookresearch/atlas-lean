# Mohar Median Eigenvalue (HOMO-LUMO) Bounds for Subcubic Graphs

Every connected graph of maximum degree at most three has both median adjacency eigenvalues in $[-\sqrt{2},\sqrt{2}]$, and in $[-1,1]$ if it is bipartite and not the Heawood graph, bounding Huckel HOMO-LUMO gaps.

Let $G$ be a finite simple graph with $n\ge 1$ vertices and adjacency eigenvalues $\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_n$, listed with multiplicity. Put $H=\lfloor (n+1)/2\rfloor$ and $L=\lceil (n+1)/2\rceil$; the median eigenvalues of $G$ are $\lambda_H$ and $\lambda_L$ (the HOMO and LUMO levels of Huckel theory for $n$ electrons), and the HOMO-LUMO index is $R(G)=\max(|\lambda_H|,|\lambda_L|)$. The graph is subcubic if its maximum degree is at most $3$. The Heawood graph is the incidence graph of the Fano plane, a cubic bipartite graph on $14$ vertices.

Theorem. (a) If $G$ is connected and subcubic, then

$$
-\sqrt{2}\le\lambda_L\le\lambda_H\le\sqrt{2}.
$$

(b) If $G$ is connected, bipartite and subcubic, and $G$ is not isomorphic to the Heawood graph, then $-1\le\lambda_L\le\lambda_H\le 1$.

The Heawood graph has median eigenvalues $\lambda_7=\sqrt{2}$ and $\lambda_8=-\sqrt{2}$, so the exception in (b) is necessary and the constant in (a) cannot be lowered.

## Context

In Huckel theory the median eigenvalues of the molecular graph are the frontier orbital energies, and their separation is the HOMO-LUMO gap that controls kinetic stability and optical properties of conjugated hydrocarbons, whose carbon skeletons are subcubic. The theorem gives sharp universal bounds on these frontier levels.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof bounds the number of eigenvalues exceeding $t$ and below $-t$, for $t=\sqrt{2}$ or $t=1$, by Cauchy interlacing applied to principal submatrices indexed by carefully chosen vertex subsets, together with quotient-matrix and partition arguments that certify enough eigenvalues in $[-t,t]$ around the median. For bipartite graphs the spectrum is symmetric, so it suffices to show at most $\lfloor n/2\rfloor$ eigenvalues exceed $1$, which requires a delicate structural decomposition of subcubic bipartite graphs and a separate analysis isolating the Heawood graph. Prerequisites: ordered real spectra of symmetric matrices with multiplicities, Cauchy interlacing and its counting corollaries, spectral symmetry of bipartite graphs, an explicit computation of the Heawood spectrum $\pm 3,\pm\sqrt{2}$ (each $\pm\sqrt{2}$ with multiplicity $6$), and the combinatorial decomposition lemmas for subcubic graphs.

## Sources

- B. Mohar, Median eigenvalues and the HOMO-LUMO index of graphs, Journal of Combinatorial Theory Series B 112 (2015) 78-92. [doi:10.1016/j.jctb.2014.12.001](https://doi.org/10.1016/j.jctb.2014.12.001)
- B. Mohar, Median eigenvalues of bipartite subcubic graphs, Combinatorics, Probability and Computing 25 (2016) 768-790. [doi:10.1017/S0963548316000201](https://doi.org/10.1017/S0963548316000201)
