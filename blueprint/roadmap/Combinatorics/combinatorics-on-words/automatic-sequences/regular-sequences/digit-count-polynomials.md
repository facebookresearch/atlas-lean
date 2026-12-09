# Polynomials in digit counts are regular sequences

Let $K\ge 2$, let $d_1,\ldots,d_t$ be digits in $\{0,\ldots,K-1\}$, and let $p\in\mathbb Z[X_1,\ldots,X_t]$. Write $z=(n)_K$ for the standard base-$K$ expansion without leading zeros, with $(0)_K$ the empty word. If $|z|_d$ counts occurrences of digit $d$, the sequence

$$
n\longmapsto p(|z|_{d_1},\ldots,|z|_{d_t})
$$

is $K$-regular over $\mathbb Z$. A finite representation can be computed from the digits and the polynomial. The digits need not be distinct, and zero can be one of them.

## Depends on

- [Digit count](../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)
- [Regular integer sequences](is-kregular-sequence.md)

## Proof depends on

- [Constant sequences are regular](is-kregular-sequence-const.md)
- [Effective sums and products of regular sequences](pointwise-operations.md)

## Proof outline

For a fixed $d$, keep a counter initially zero and increment it precisely when the digit read equals $d$. The update on the pair consisting of the counter and the constant $1$ is linear over $\mathbb Z$. No digit is read at $n=0$, even when $d=0$. Evaluate $p$ on these counter sequences using its integer coefficients, sums and pointwise products.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.2 and Remark 1.1; the latter cites Allouche and Shallit, “The ring of $k$-regular sequences”, Theorem 6.1, for a single digit count.
