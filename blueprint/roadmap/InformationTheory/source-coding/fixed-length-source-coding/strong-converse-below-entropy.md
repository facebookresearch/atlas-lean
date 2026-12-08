# Strong converse below entropy

Let $X_1,X_2,\ldots$ be independent and identically distributed on a finite alphabet with entropy $H=H(X_1)$ in bits. If $0\leq R<H$, every sequence of fixed-length binary block codes with bit budgets $m_n=\lceil nR\rceil$ has probability of decoding error tending to one as $n\to\infty$.

## Depends on

- [Fixed-length binary block codes and their error](fixed-length-binary-block-code.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [AEP and typical sets (finite iid)](../remaining-clauses-of-aep-and-typical-sets.md)

## Proof

The encoder is injective on the set of correctly decoded blocks, since a binary word can decode to only one block. There are therefore at most $2^{m_n}$ correctly decoded blocks. For $0<\varepsilon<H-R$, every block in the typical set $A_\varepsilon^{(n)}$ has probability at most $2^{-n(H-\varepsilon)}$. Consequently the probability of correct decoding is at most

$$\Pr[X^n\notin A_\varepsilon^{(n)}]+2^{m_n-n(H-\varepsilon)}.$$

The first term tends to zero by the AEP, and the second tends to zero because $m_n\leq nR+1$ and $R<H-\varepsilon$. This also covers the zero-bit budget when $H>0$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [author manuscript](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), Theorem 11.2 and Corollary 11.3 (the finite-block error bound and the $R<H$ limit).
