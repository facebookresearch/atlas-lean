# Yule variance of Sackin plus cophenetic index

This page gives the exact variance of the combined index, the Sackin index plus the total cophenetic index, of a random rooted binary phylogenetic tree with $n$ leaves drawn from the Yule model, for every number $n$ of leaves.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define

- the **Sackin index** $S(T)=\sum_{\ell}\delta_T(\ell)$, the sum over leaves $\ell$ of their depths $\delta_T(\ell)$ (number of edges from the root);
- the **total cophenetic index** $\Phi(T)=\sum_{1\le i<j\le n}\varphi_T(i,j)$, where $\varphi_T(i,j)$ is the depth of the lowest common ancestor of leaves $i$ and $j$;
- the **combined index** $\overline\Phi=S+\Phi$.

Let $\overline\Phi_n=\overline\Phi(T_n)$. Write $E_Y$ for expectation and $\sigma_Y^2$ for variance under $P_Y$, and $\binom{n}{4}=n(n-1)(n-2)(n-3)/24$. The mean used is $E_Y(\overline\Phi_n)=n(n-1)$.

**Theorem.** For every $n\ge 1$,

$$\sigma_Y^2(\overline\Phi_n)=2\binom{n}{4}.$$

## Depends on

- [Recursive shape indices and the Yule second-moment recursion](recursive-shape-indices-and-the-yule-second-moment-recursion.md)

## Proof depends on

None.

## Expansion

Both indices are recursive: for $T=T_k\,\widehat{\ }\,T'_{n-k}$ (root splitting into subtrees with $k$ and $n-k$ leaves), $S(T)=S(T_k)+S(T'_{n-k})+n$ and $\Phi(T)=\Phi(T_k)+\Phi(T'_{n-k})+\binom{k}{2}+\binom{n-k}{2}$. Under the Yule model the root split size is uniform on $\{1,\dots,n-1\}$ and the two subtrees are independent Yule trees, which yields a linear recursion for the second moment. Subtracting the squared known mean gives the variance. Exact variances are what is needed to standardize these statistics in tests of the Yule null model for trees of any size.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 6, section on the variance of $\overline\Phi=S+\Phi$, <https://doi.org/10.48550/arXiv.1202.6573>.
