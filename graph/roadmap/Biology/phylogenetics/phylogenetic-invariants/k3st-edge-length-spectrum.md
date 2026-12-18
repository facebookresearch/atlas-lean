# The sparse K3ST edge-length spectrum

Let $n\ge 1$ and let $T$ be a finite undirected tree without vertices of degree two whose degree-one vertices are labeled bijectively by $0,1,\ldots,n$. Write $[n]=\{1,\ldots,n\}$ and let $E(T)$ be the edge set. For each edge $e$, let $C$ be the set of leaf labels in the component of $T-e$ not containing leaf $0$, and write $e_C=e$. Give each edge nonnegative real weights $q_e(\alpha),q_e(\beta),q_e(\gamma)$ for the three K3ST substitution types. The edge-length spectrum $Q_T$ is the real matrix with rows and columns indexed by subsets of $[n]$, with entries

$$
(Q_T)_{C,\varnothing}=q_{e_C}(\alpha),\qquad (Q_T)_{\varnothing,C}=q_{e_C}(\beta),\qquad (Q_T)_{C,C}=q_{e_C}(\gamma)
$$

for each edge $e_C$. Its entry at $(\varnothing,\varnothing)$ is $-\sum_{e\in E(T)}(q_e(\alpha)+q_e(\beta)+q_e(\gamma))$, and all other entries are zero.

## Depends on

- [The Klein group of K3ST substitutions](k3st-substitution-group.md)

## Proof depends on

None.

## Sources

- M. D. Hendy and S. Snir, “Hadamard conjugation for the Kimura 3ST model: combinatorial proof using path sets,” IEEE/ACM Transactions on Computational Biology and Bioinformatics 5 (2008), 461–471, doi:10.1109/TCBB.2007.70227; arXiv:q-bio/0505055v2, Section 3, edge-split indexing on p. 9 and defining display for the entries of the edge-length spectrum on p. 10.
