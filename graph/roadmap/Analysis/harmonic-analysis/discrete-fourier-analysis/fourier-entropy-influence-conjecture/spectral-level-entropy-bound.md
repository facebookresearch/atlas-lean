# Entropy of Fourier level weights is at most three times total influence

Let $n$ be a nonnegative integer, write $[n]=\{1,\ldots,n\}$, and let $f:\{-1,1\}^n\to\{-1,1\}$. For $S\subseteq[n]$, put $\widehat f(S)=\mathbb E_x[f(x)\prod_{i\in S}x_i]$, with $x$ uniform on the cube and the empty product equal to $1$. For each integer $0\le k\le n$, write $W_k=\sum_{S\subseteq[n],\,|S|=k}\widehat f(S)^2$. Then

$$\sum_{k=0}^n W_k\log_2\frac{1}{W_k}\le 3\,\mathrm I[f],$$

where $\mathrm I[f]$ is total influence for the uniform cube and a summand with $W_k=0$ contributes zero.

## Depends on

- [Boolean cube](../fourier-analysis-on-the-boolean-cube/bool-cube.md)
- [Total influence on the Boolean cube](../influences-and-the-noise-operator-on-the-boolean/bool-total-influence.md)

## Proof depends on

- [Influence lower bound from nonconstant Fourier mass](nonconstant-fourier-mass-influence.md)
- [Total influence in Fourier form](../influences-and-the-noise-operator-on-the-boolean/bool-total-influence-eq-sum-card-mul-sq.md)

## Sources

- R. O’Donnell, J. Wright, and Y. Zhou, "The Fourier Entropy–Influence Conjecture for certain classes of Boolean functions", Automata, Languages and Programming (ICALP 2011), Part I, Springer, 2011; author version https://www.cs.cmu.edu/~odonnell/papers/fei.pdf, §3, Theorem 5, proved in §3.2.
