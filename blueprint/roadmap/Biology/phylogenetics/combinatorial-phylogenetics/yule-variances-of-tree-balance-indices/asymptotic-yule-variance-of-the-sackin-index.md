# Asymptotic Yule variance of the Sackin index

This page gives the expansion, for a large number $n$ of leaves and up to an error of order $1/n$, of the variance of the Sackin index of a random rooted binary phylogenetic tree drawn from the Yule model.

**Setting.** Let $\mathcal T_n$ be the set of rooted binary phylogenetic trees on the leaf set $\{1,\dots,n\}$, and let $T_n$ be drawn from the Yule (pure-birth, equal-rates Markov) distribution $P_Y$ on $\mathcal T_n$. For $T\in\mathcal T_n$ define the **Sackin index** $S(T)=\sum_{\ell}\delta_T(\ell)$, the sum over leaves $\ell$ of their depths $\delta_T(\ell)$ (number of edges from the root). Let $S_n=S(T_n)$ and write $\sigma_Y^2$ for variance under $P_Y$. Write $H_n=\sum_{k=1}^n 1/k$ and $H_n^{(2)}=\sum_{k=1}^n 1/k^2$. Let $\gamma=\lim_{n\to\infty}(H_n-\ln n)$ be Euler's constant, and let $O(1/n)$ denote a term whose absolute value is at most a constant times $1/n$.

**Theorem.** As $n\to\infty$,

$$\sigma_Y^2(S_n)=\Big(7-\frac{2\pi^2}{3}\Big)n^2+n\big(3-2\ln n-2\gamma\big)-3+O(1/n).$$

## Depends on

- [Yule variance of the Sackin index](yule-variance-of-the-sackin-index.md)

## Proof depends on

- [Yule variance of the Sackin index](yule-variance-of-the-sackin-index.md)

## Expansion

The asymptotics follow from the exact variance and from $H_n=\ln n+\gamma+\tfrac{1}{2n}+O(n^{-2})$ and $H_n^{(2)}=\pi^2/6-1/n+O(n^{-2})$. So the Sackin index has standard deviation of order $n$.

## Sources

- Gabriel Cardona, Arnau Mir, Francesc Rosselló, "Exact formulas for the variance of several balance indices under the Yule model", arXiv:1202.6573 (2012). Corollary 3, Section "The variance of Sackin's index", <https://doi.org/10.48550/arXiv.1202.6573>.
