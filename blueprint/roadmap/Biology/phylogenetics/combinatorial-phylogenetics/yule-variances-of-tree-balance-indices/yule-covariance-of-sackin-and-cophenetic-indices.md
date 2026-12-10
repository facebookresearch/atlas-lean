# Yule covariance of Sackin and cophenetic indices

This page gives the exact covariance between the Sackin index and the total cophenetic index of a random rooted binary phylogenetic tree with $n$ leaves drawn from the Yule model, for every number $n$ of leaves.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define

- the **Sackin index** $S(T)=\sum_{\ell}\delta_T(\ell)$, the sum over leaves $\ell$ of their depths $\delta_T(\ell)$ (number of edges from the root);
- the **total cophenetic index** $\Phi(T)=\sum_{1\le i<j\le n}\varphi_T(i,j)$, where $\varphi_T(i,j)$ is the depth of the lowest common ancestor of leaves $i$ and $j$.

Write $H_n=\sum_{k=1}^n 1/k$ and $H_n^{(2)}=\sum_{k=1}^n 1/k^2$, and let $S_n=S(T_n)$, $\Phi_n=\Phi(T_n)$. Write $\operatorname{Cov}_Y$ for covariance under $P_Y$.

**Theorem.** For every $n\ge 1$, the covariance of the two indices is

$$\operatorname{Cov}_Y(S_n,\Phi_n)=4n\left(nH_n^{(2)}+H_n\right)+\frac{1}{6}n\left(n^2-51n+2\right).$$

## Depends on

- [Recursive shape indices and the Yule second-moment recursion](recursive-shape-indices-and-the-yule-second-moment-recursion.md)

## Proof depends on

- [Yule variance of the Sackin index](yule-variance-of-the-sackin-index.md)
- [Yule variance of the total cophenetic index](yule-variance-of-the-total-cophenetic-index.md)
- [Yule variance of Sackin plus cophenetic index](yule-variance-of-sackin-plus-cophenetic-index.md)

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 9, section on the covariance of $S$ and $\Phi$ (also stated in the Introduction), <https://doi.org/10.48550/arXiv.1202.6573>.
