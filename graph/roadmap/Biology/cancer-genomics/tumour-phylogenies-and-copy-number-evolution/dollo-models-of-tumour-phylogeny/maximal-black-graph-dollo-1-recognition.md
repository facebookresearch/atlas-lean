# Polynomial-time recognition of maximal black graphs for Dollo-1 phylogenies

**Theorem (Bonizzoni et al., Algorithm complexity and §6, pp. 25–26).** Let $M$ be a binary matrix with $n$ species as rows and $m$ characters as columns. Form the bipartite graph with species and characters as its two parts, placing a black edge between species $s$ and character $c$ exactly when $M_{sc}=1$. Write $S_c=\{s : M_{sc}=1\}$ for the species set of character $c$. Suppose the graph is maximal in the sense that $S_c \not\subseteq S_{c'}$ for every pair of distinct characters $c$ and $c'$. There is an algorithm that decides whether $M$ admits a Dollo-1 phylogeny in $O(n^3m^2)$ worst-case time.

## Depends on

- [Complete binary matrix with a Dollo(k) phylogeny](../has-dollo-phylogeny.md)

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Mauricio Soto Gomez, and Gabriella Trucco, *On recognizing graphs representing Persistent Perfect Phylogenies*, arXiv:2507.18281v1 (2025), §1 (p. 1) for the incidence encoding, abstract and §6 (p. 26) for maximal-graph recognition, and “Algorithm complexity” (pp. 25–26) for the running time. <https://arxiv.org/abs/2507.18281v1>
