# Yule expected squared path-difference distance

This page gives the mean of the squared path-difference (Farris) distance between two independent random rooted binary phylogenetic trees with $n$ leaves drawn from the Yule model. This mean tells whether two observed trees are closer than random Yule trees.

**Setting.** Let $\mathcal{BT}_n$ be the set of rooted binary phylogenetic trees with leaves $\{1,\dots,n\}$, and $d_T(i,j)$ the number of edges on the path between leaves $i,j$ of $T$. The *path-difference distance* (Farris) is

$$
d_\nu(T,T')=\Big(\sum_{1\le i<j\le n}\big(d_T(i,j)-d_{T'}(i,j)\big)^2\Big)^{1/2}.
$$

Under the *Yule* (equal-rate Markov) model a tree grows by splitting a uniformly chosen leaf, then labels are assigned uniformly; equivalently $P_Y(T)=\frac{2^{n-1}}{n!}\prod_{v}\frac1{\ell_T(v)-1}$ over internal nodes $v$, where $\ell_T(v)$ is the number of leaves below $v$. Write $E_Y$ for the expected value under the Yule model. Let $H_n=\sum_{i\le n}1/i$ and $H^{(2)}_n=\sum_{i\le n}1/i^2$, and let $N_n^2=d_\nu(T,T')^2$ for independent Yule trees $T,T'$.

**Theorem.** For $n\ge2$,

$$
E_Y(N_n^2)=\frac{2n}{n-1}\Big(2(n^2+24n+7)H_n+13n^2-46n+1-16(n+1)H_n^2-8(n^2-1)H_n^{(2)}\Big).
$$

## Expansion

As a check, the formula gives $E_Y(N_2^2)=0$ (one tree) and grows like $E_Y(N_n^2)\sim4n^2\ln n$, which calibrates whether two observed trees are closer than random Yule trees.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "The expected value under the Yule model of the squared path-difference distance", arXiv:1203.2503 (2012), Section 3, Theorem 1, <https://doi.org/10.48550/arXiv.1203.2503>.
