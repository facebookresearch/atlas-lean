# Achievability above entropy

Let $X_1,X_2,\ldots$ be independent and identically distributed on a finite alphabet with entropy $H=H(X_1)$ in bits. For every real $R>H$, there is a sequence of fixed-length binary block codes with bit budgets $m_n=\lceil nR\rceil$ for which the probability of decoding error tends to zero as $n\to\infty$.

## Depends on

- [Fixed-length binary block codes and their error](fixed-length-binary-block-code.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [AEP and typical sets (finite iid)](../remaining-clauses-of-aep-and-typical-sets.md)

## Proof

Fix $0<\varepsilon<R-H$ and let $A_\varepsilon^{(n)}$ be the typical set of positive-probability blocks. Its cardinality is at most $2^{n(H+\varepsilon)}$, which is at most $2^{m_n}$. Assign distinct $m_n$-bit words to the typical blocks and decode those words back to their assigned blocks. Extend the encoder and decoder arbitrarily elsewhere. Only atypical blocks can be misdecoded, so the error probability is at most $1-\Pr[X^n\in A_\varepsilon^{(n)}]$, which tends to zero.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [author manuscript](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), Corollary 11.3 (the $R>H$ limit).
