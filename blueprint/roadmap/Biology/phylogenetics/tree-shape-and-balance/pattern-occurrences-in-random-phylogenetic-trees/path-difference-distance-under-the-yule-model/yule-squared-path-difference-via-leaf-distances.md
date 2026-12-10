# Yule squared path difference via leaf distances

This page asks how the mean squared path-difference distance between two independent random Yule trees can be written in terms of quantities of a single Yule tree: the mean sum of leaf-to-leaf distances and the mean sum of their squares.

**Setting.** Let $\mathcal{BT}_n$ be the set of rooted binary phylogenetic trees with leaves $\{1,\dots,n\}$, and $d_T(i,j)$ the number of edges on the path between leaves $i,j$ of $T$. The *path-difference distance* (Farris) is

$$
d_\nu(T,T')=\Big(\sum_{1\le i<j\le n}\big(d_T(i,j)-d_{T'}(i,j)\big)^2\Big)^{1/2}.
$$

Under the *Yule* (equal-rate Markov) model a tree grows by splitting a uniformly chosen leaf, then labels are assigned uniformly; equivalently $P_Y(T)=\frac{2^{n-1}}{n!}\prod_{v}\frac1{\ell_T(v)-1}$ over internal nodes $v$, where $\ell_T(v)$ is the number of leaves below $v$. Write $E_Y$ for the expected value under the Yule model. For a random $T$ put $D_n=\sum_{i<j}d_T(i,j)$ and $D_n^{(2)}=\sum_{i<j}d_T(i,j)^2$, and let $N_n^2=d_\nu(T,T')^2$ for independent Yule trees $T,T'$. Here $\binom n2=n(n-1)/2$ is the number of pairs of leaves.

**Proposition.** $\displaystyle E_Y(N_n^2)=2\Big(E_Y(D^{(2)}_n)-\frac{E_Y(D_n)^2}{\binom n2}\Big).$

## Expansion

Expanding the square and using independence of $T,T'$ gives, pair by pair, $2E[d_T(i,j)^2]-2E[d_T(i,j)]^2$; exchangeability of leaf labels under the Yule model makes $E[d_T(i,j)]=E_Y(D_n)/\binom n2$ for every pair, which yields the reduction.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "The expected value under the Yule model of the squared path-difference distance", arXiv:1203.2503 (2012), Section 3, Proposition 2, <https://doi.org/10.48550/arXiv.1203.2503>.
