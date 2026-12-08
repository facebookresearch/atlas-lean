# Yule variance of the total cophenetic index

This page gives the exact variance of the total cophenetic index of a random rooted binary phylogenetic tree with $n$ leaves drawn from the Yule model, for every number $n$ of leaves.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define the **total cophenetic index** $\Phi(T)=\sum_{1\le i<j\le n}\varphi_T(i,j)$, where $\varphi_T(i,j)$ is the depth (number of edges from the root) of the lowest common ancestor of leaves $i$ and $j$. Write $H_n=\sum_{k=1}^n 1/k$ and $H_n^{(2)}=\sum_{k=1}^n 1/k^2$, and let $\Phi_n=\Phi(T_n)$. Write $E_Y$ for expectation and $\sigma_Y^2$ for variance under $P_Y$. The mean used is $E_Y(\Phi_n)=n(n-1)-2n(H_n-1)$.

**Theorem.** For every $n\ge 1$,

$$\sigma_Y^2(\Phi_n)=\frac{1}{12}\left(n^4-10n^3+131n^2-2n\right)-4n^2H_n^{(2)}-6nH_n.$$

## Depends on

- [Recursive shape indices and the Yule second-moment recursion](recursive-shape-indices-and-the-yule-second-moment-recursion.md)

## Proof depends on

None.

## Expansion

The total cophenetic index is recursive: for $T=T_k\,\widehat{\ }\,T'_{n-k}$ (root splitting into subtrees with $k$ and $n-k$ leaves), $\Phi(T)=\Phi(T_k)+\Phi(T'_{n-k})+\binom{k}{2}+\binom{n-k}{2}$. Under the Yule model the root split size is uniform on $\{1,\dots,n-1\}$ and the two subtrees are independent Yule trees, which yields a linear recursion for the second moment. Solving it uses closed forms for sums of harmonic numbers such as $\sum_{k=1}^{n-1}H_k^2=nH_n^2-(2n+1)H_n+2n$ and $\sum_{k=1}^{n-1}H_k/(k+1)=\tfrac12(H_n^2-H_n^{(2)})$. Subtracting the squared known mean gives the variance. The variance formula for $\Phi$ in the paper's introduction contains a typo; the corollary version stated here agrees with exact enumeration of the Yule recursion for small $n$. Exact variances are what is needed to standardize these statistics in tests of the Yule null model for trees of any size.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 4, Section "The variance of the total cophenetic index $\Phi$", <https://doi.org/10.48550/arXiv.1202.6573>.
