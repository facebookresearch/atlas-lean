# A zero digit matrix relates growth to the joint spectral radius

Let $K\ge 2$ be an integer, and let $F_0,\ldots,F_{K-1}$ be square matrices of a common positive dimension over a subring of the real algebraic numbers, with $F_0=0$. Write $F(n)$ for the product along the standard base-$K$ digits, least significant first, with $F(0)=I$. For any $b>0$, the joint spectral radius of $\{F_1,\ldots,F_{K-1}\}$ is at most $b$ if and only if, for every $\varepsilon>0$,

$$
\|F(n)\|\in O\!\left(n^{\log_K b+\varepsilon}\right)\quad(n\to\infty).
$$

Here the joint spectral radius is the limit of the $s$th roots of the maximum norms of all length-$s$ products, using a fixed submultiplicative matrix norm. In particular, the threshold $b=1$ asks whether the digit products are $O(n^\varepsilon)$ for **every** positive $\varepsilon$.

## Depends on

- [The digit-matrix product of zero is the identity](k-digit-matrix-prod-zero.md)
- [Joint spectral radius and boundedness of matrix products](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/boundedness-of-all-products-of-two-matrices-is.md)

## Proof depends on

## Proof outline

A word of $s\ge 1$ nonzero digits represents an integer $n$ between $K^{s-1}$ and $K^s-1$. Every length-$s$ product of the nonzero-digit generators occurs this way, and any product using digit zero vanishes. Thus the length-$s$ maximum is also the maximum of $\|F(n)\|$ on this interval. A bound of order $n^{\log_K b+\varepsilon}$ there is equivalent, up to constants independent of $s$, to one of order $(bK^\varepsilon)^s$. Taking $s$th roots and letting $\varepsilon$ tend to zero gives the threshold. Conversely a spectral radius at most $b$ puts these roots eventually below $bK^\varepsilon$ for each $\varepsilon>0$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), Proposition 3.6 (upper-bound criterion) and Corollary G with their proofs.
