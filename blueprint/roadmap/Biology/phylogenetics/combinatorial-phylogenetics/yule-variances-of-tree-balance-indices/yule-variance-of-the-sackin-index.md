# Yule variance of the Sackin index

This page gives the exact variance of the Sackin index of a random rooted binary phylogenetic tree with $n$ leaves drawn from the Yule model, for every number $n$ of leaves.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define the **Sackin index** $S(T)=\sum_{\ell}\delta_T(\ell)$, the sum over leaves $\ell$ of their depths $\delta_T(\ell)$ (number of edges from the root). Write $H_n=\sum_{k=1}^n 1/k$ and $H_n^{(2)}=\sum_{k=1}^n 1/k^2$, and let $S_n=S(T_n)$. Write $E_Y$ for expectation and $\sigma_Y^2$ for variance under $P_Y$. The mean used is $E_Y(S_n)=2n(H_n-1)$.

**Theorem.** For every $n\ge 1$,

$$\sigma_Y^2(S_n)=7n^2-4n^2H_n^{(2)}-2nH_n-n.$$

## Depends on

- [Recursive shape indices and the Yule second-moment recursion](recursive-shape-indices-and-the-yule-second-moment-recursion.md)

## Proof depends on

None.

## Expansion

The Sackin index is recursive: for $T=T_k\,\widehat{\ }\,T'_{n-k}$ (root splitting into subtrees with $k$ and $n-k$ leaves), $S(T)=S(T_k)+S(T'_{n-k})+n$. Under the Yule model the root split size is uniform on $\{1,\dots,n-1\}$ and the two subtrees are independent Yule trees, which yields a linear recursion for the second moment. Solving it uses closed forms for sums of harmonic numbers such as $\sum_{k=1}^{n-1}H_k^2=nH_n^2-(2n+1)H_n+2n$ and $\sum_{k=1}^{n-1}H_k/(k+1)=\tfrac12(H_n^2-H_n^{(2)})$. Subtracting the squared known mean gives the variance. Exact variances are what is needed to standardize these statistics in tests of the Yule null model for trees of any size.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 2, Section "The variance of Sackin's index", <https://doi.org/10.48550/arXiv.1202.6573>.
