# Cover-Hart pointwise bound for posterior probabilities

Let $p_1,\ldots,p_M$ be nonnegative posterior probabilities summing to one, with $M\ge 2$. Choose any $k$ with $p_k=\max_j p_j$ and put $b=1-p_k$. Then

$$
\sum_{j\ne k}p_j^2\ge\frac{b^2}{M-1},
\qquad
1-\sum_{j=1}^M p_j^2\le 2b-\frac{M}{M-1}b^2.
$$

For $M=2$ the second bound is an equality.

## Depends on

- [Probability vectors](../../../bayesian-inference-and-sampling/conjugate-priors/prob-vectors.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, §VI, (20)–(21), p. 24, for two classes, and (31)–(36), p. 25, for the multiclass inequalities.
