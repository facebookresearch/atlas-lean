# Yule expected sum of leaf distances

This page gives the mean, under the Yule model, of the sum over all pairs of leaves of the number of edges between them, in a random rooted binary phylogenetic tree with $n$ leaves.

**Setting.** Let $\mathcal{BT}_n$ be the set of rooted binary phylogenetic trees with leaves $\{1,\dots,n\}$, and $d_T(i,j)$ the number of edges on the path between leaves $i,j$ of $T$. Under the *Yule* (equal-rate Markov) model a tree grows by splitting a uniformly chosen leaf, then labels are assigned uniformly; equivalently $P_Y(T)=\frac{2^{n-1}}{n!}\prod_{v}\frac1{\ell_T(v)-1}$ over internal nodes $v$, where $\ell_T(v)$ is the number of leaves below $v$. Write $E_Y$ for the expected value under the Yule model. Let $H_n=\sum_{i\le n}1/i$. For a random $T$ put $D_n=\sum_{i<j}d_T(i,j)$.

**Theorem.** $E_Y(D_n)=2n(n+1)H_n-4n^2$.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "The expected value under the Yule model of the squared path-difference distance", arXiv:1203.2503 (2012), Section 3, formula for $E_Y(D_n)$ after Proposition 2 (credited there to Mir, Rosselló, Rotger), <https://doi.org/10.48550/arXiv.1203.2503>.
