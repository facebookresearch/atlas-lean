# Asymptotic Yule variance of the cophenetic index

This page gives the expansion, for a large number $n$ of leaves and up to an error of order $1/n$, of the variance of the total cophenetic index of a random rooted binary phylogenetic tree drawn from the Yule model.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define the **total cophenetic index** $\Phi(T)=\sum_{1\le i<j\le n}\varphi_T(i,j)$, where $\varphi_T(i,j)$ is the depth (number of edges from the root) of the lowest common ancestor of leaves $i$ and $j$. Let $\Phi_n=\Phi(T_n)$ and write $\sigma_Y^2$ for variance under $P_Y$. Write $H_n=\sum_{k=1}^n 1/k$ and $H_n^{(2)}=\sum_{k=1}^n 1/k^2$. Let $\gamma=\lim_{n\to\infty}(H_n-\ln n)$ be Euler's constant, and let $O(1/n)$ denote a term whose absolute value is at most a constant times $1/n$.

**Theorem.** As $n\to\infty$,

$$\sigma_Y^2(\Phi_n)=\frac{n^4}{12}-\frac{5}{6}n^3+\Big(\frac{131}{12}-\frac{2\pi^2}{3}\Big)n^2-6n\ln n+\Big(\frac{23}{6}-6\gamma\Big)n-5+O(1/n).$$

## Depends on

- [Yule variance of the total cophenetic index](yule-variance-of-the-total-cophenetic-index.md)

## Proof depends on

- [Yule variance of the total cophenetic index](yule-variance-of-the-total-cophenetic-index.md)

## Expansion

The asymptotics follow from the exact variance and from $H_n=\ln n+\gamma+\tfrac{1}{2n}+O(n^{-2})$ and $H_n^{(2)}=\pi^2/6-1/n+O(n^{-2})$. So the cophenetic index has standard deviation of order $n^2$.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 5, Section "The variance of the total cophenetic index $\Phi$", <https://doi.org/10.48550/arXiv.1202.6573>.
