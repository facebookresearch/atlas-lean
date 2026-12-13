# Longuet-Higgins NBMO and Cvetković–Gutman tree nullity theorem

A bipartite molecular graph has at least $n-2\nu$ nonbonding orbitals, $\nu$ the size of a maximum matching; for trees and forests this is an equality, so a tree has a zero eigenvalue exactly when it has no Kekulé structure.

Let $G$ be a finite simple graph with $n\ge1$ vertices and adjacency matrix $A$; its nullity $\eta(G)$ is the multiplicity of $0$ as an eigenvalue of $A$, i.e. the number of nonbonding molecular orbitals (eigenvalue $\alpha$ of the Hückel matrix $\alpha I+\beta A$ with $\beta\ne0$). Let $\nu(G)$ be the matching number, the maximum number of pairwise disjoint edges.

(a) If $G$ is bipartite with parts $V_+$, $V_-$ (either may be empty), then

$$\eta(G)\ge n-2\nu(G)\ge\big||V_+|-|V_-|\big|.$$

(b) If $G$ is a forest, then $\eta(G)=n-2\nu(G)$. In particular a tree is nonsingular iff it has a perfect matching (a Kekulé structure), and then $n$ is even.

Both hypotheses matter: the even cycle $C_4$ is bipartite with $n-2\nu=0$ but $\eta(C_4)=2$, so (b) fails for bipartite graphs with cycles; the triangle has $n-2\nu=1$ but $\eta(K_3)=0$, so (a) fails without bipartiteness.

## Context

Graduate quantum chemistry. Longuet-Higgins related nonbonding orbitals of alternant hydrocarbons to the imbalance between starred and unstarred atoms and to the absence of Kekulé structures; such molecules are predicted to be open-shell or highly reactive. Cvetković and Gutman showed that for acyclic skeletons the count is exact; the tree nullity theorem is also presented in Gutman and Polansky, Ch. 6.

## Depends on

- [Hückel matrix of a graph](huckel-matrix.md)

## Proof depends on

- [Sachs' coefficient theorem for molecular characteristic polynomials](../../../GraphTheory/algebraic-graph-theory/graph-energy-and-spectral-bounds/sachs-coefficient-theorem.md)

## Proof sketch

(a) Order the vertices $V_+,V_-$; then $A=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$ and $\operatorname{rank}A=2\operatorname{rank}B$. A nonzero $r\times r$ minor of the $0/1$ matrix $B$ has a nonzero permutation term, i.e. $r$ disjoint edges, so $\operatorname{rank}B\le\nu(G)$ and $\eta=n-\operatorname{rank}A\ge n-2\nu$; also $\nu\le\min(|V_+|,|V_-|)$. (b) By Sachs' theorem a forest has $\phi(G,x)=\sum_{j=0}^{\nu}(-1)^jm(G,j)x^{n-2j}$ with $m(G,\nu)\ge1$, so the lowest-order nonzero term is $x^{n-2\nu}$ and $0$ is a root of multiplicity exactly $n-2\nu$.

## Sources

- H. C. Longuet-Higgins, *Some Studies in Molecular Orbital Theory I. Resonance Structures and Molecular Orbitals in Unsaturated Hydrocarbons*, The Journal of Chemical Physics 18(3) (1950) 265–274. <https://doi.org/10.1063/1.1747618>
- Dragoš M. Cvetković and Ivan Gutman, *The algebraic multiplicity of the number zero in the spectrum of a bipartite graph*, Matematički Vesnik 9(24) (1972) 141–150.
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, Ch. 6, *Special Molecular Graphs*, pp. 46–66. <https://doi.org/10.1007/978-3-642-70982-1>
