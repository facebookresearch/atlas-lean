# Polynomials in digit counts are effectively $k$-regular

Fix an integer $k\ge 2$. Let $p\in\mathbb Z[X_1,\ldots,X_t]$ and choose digits $d_1,\ldots,d_t\in\{0,\ldots,k-1\}$. For $n\in\mathbb N_0$, let $z=(n)_k$ be the standard expansion without leading zeros, with $(0)_k$ the empty word. Write $|z|_d$ for the number of occurrences of $d$ in $z$. The integer sequence

$$
n\longmapsto p\bigl(|z|_{d_1},\ldots,|z|_{d_t}\bigr)
$$

is effectively $k$-regular over $\mathbb Z$: its finite representation can be constructed from the polynomial and the digits.

Each individual digit count is $k$-regular. Evaluating the polynomial uses constant sequences, termwise sums and termwise products. In particular, the digit $0$ may be counted, but leading zeros are never counted.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Digit counts in a canonical expansion](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)

## Proof depends on

- [Regularity of constant sequences](../is-kregular-sequence-const.md)
- [Effective termwise addition of $k$-regular sequences](termwise-sum.md)
- [Effective termwise multiplication of $k$-regular sequences](termwise-product.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.2 and 1.5, Remark 1.1 (citing Allouche and Shallit, Theorem 6.1, for the individual digit counts).
