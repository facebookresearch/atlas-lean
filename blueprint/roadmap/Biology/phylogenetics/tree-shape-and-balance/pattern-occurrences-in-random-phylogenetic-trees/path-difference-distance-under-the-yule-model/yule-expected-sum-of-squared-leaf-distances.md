# Yule expected sum of squared leaf distances

This page gives the mean, under the Yule model, of the sum over all pairs of leaves of the squared number of edges between them, in a random rooted binary phylogenetic tree with $n$ leaves.

**Setting.** Let $\mathcal{BT}_n$ be the set of rooted binary phylogenetic trees with leaves $\{1,\dots,n\}$, and $d_T(i,j)$ the number of edges on the path between leaves $i,j$ of $T$. Under the *Yule* (equal-rate Markov) model a tree grows by splitting a uniformly chosen leaf, then labels are assigned uniformly; equivalently $P_Y(T)=\frac{2^{n-1}}{n!}\prod_{v}\frac1{\ell_T(v)-1}$ over internal nodes $v$, where $\ell_T(v)$ is the number of leaves below $v$. Write $E_Y$ for the expected value under the Yule model. Let $H_n=\sum_{i\le n}1/i$ and $H^{(2)}_n=\sum_{i\le n}1/i^2$. For a random $T$ put $D_n^{(2)}=\sum_{i<j}d_T(i,j)^2$.

**Theorem.**

$$
E_Y(D^{(2)}_n)=8n(n+1)\big(H_n^2-H_n^{(2)}\big)-2n(15n+7)H_n+45n^2-n .
$$

## Expansion

$E_Y(D^{(2)}_n)$ is computed by recursion on the root split: writing $T=T_1\,\widehat{}\,T_2$ with $|T_1|=k$ (uniform on $1,\dots,n-1$ under Yule), $D^{(2)}(T)$ decomposes into $D^{(2)}(T_1)+D^{(2)}(T_2)$ plus cross terms in the depth sums $S(T_i)$ and squared-depth sums $S^{(2)}(T_i)$ and $4k(n-k)$; the resulting recurrences are solved with harmonic-sum identities such as $\sum_{k<n}H_k/(k+1)=\tfrac12(H_n^2-H_n^{(2)})$.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "The expected value under the Yule model of the squared path-difference distance", arXiv:1203.2503 (2012), Section 3, Theorem 3 (proved in the Appendix), <https://doi.org/10.48550/arXiv.1203.2503>.
