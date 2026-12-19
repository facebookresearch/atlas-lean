# Jacquet-Szpankowski central limit theorem for Lempel-Ziv parsing

For the Lempel–Ziv incremental parsing of a random binary string from an asymmetric memoryless source, the number of phrases has mean of order n h / log n and variance of order n / log² n, and satisfies a central limit theorem.

Let $X_1\cdots X_n$ be i.i.d. binary letters with $\mathbb P(X_i=1)=p\in(0,1)$, $p\ne\tfrac12$ (asymmetric Bernoulli source), with $q=1-p$, entropy $h=-p\log p-q\log q$ and $h_2=p\log^2p+q\log^2q$, natural logarithms throughout, and let $M_n$ be the number of phrases in the Lempel–Ziv 1978 parsing of $X_1\cdots X_n$.

**Theorem (Jacquet–Szpankowski, 1995).** Under the hypotheses above, $h_2>h^2$ and

$$
\mathbb E\,M_n\sim\frac{h\,n}{\log n},\qquad \mathrm{Var}\,M_n\sim\frac{(h_2-h^2)\,n}{\log^2 n},\qquad \frac{M_n-\mathbb E\,M_n}{\sqrt{\mathrm{Var}\,M_n}}\ \Longrightarrow\ \mathcal N(0,1).
$$

In the source's convention the digital search tree of the phrases has an empty root, and each phrase is stored at a node whose depth equals the phrase length, so $n$ equals the total path length of the tree, up to the last incomplete phrase. The path length of a digital search tree built from independent strings is analysed by Poissonization, Mellin transforms and analytic depoissonization, and the result is transferred to the phrase count by inverting this relation. The source states the theorem for the asymmetric Bernoulli source; the symmetric case $p=\tfrac12$ has $h_2=h^2$ and a different variance order.

## Depends on

- [LZ78 incremental parsing and phrase-count bound](../../../../InformationTheory/source-coding/lz78-incremental-parsing-and-phrase-count-bound.md)

## Proof depends on

- [LZ78 incremental parsing and phrase-count bound](../../../../InformationTheory/source-coding/lz78-incremental-parsing-and-phrase-count-bound.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. LZ78 parsing and its equivalence with digital search trees.
2. Poissonization, Mellin transforms and analytic depoissonization of path-length moments.
3. Mean, variance and central limit theorem for the number of phrases.

## Sources

- [P. Jacquet and W. Szpankowski, *Asymptotic behavior of the Lempel-Ziv parsing scheme and digital search trees*, Theoretical Computer Science (1995)](https://doi.org/10.1016/0304-3975(94)00298-w)
