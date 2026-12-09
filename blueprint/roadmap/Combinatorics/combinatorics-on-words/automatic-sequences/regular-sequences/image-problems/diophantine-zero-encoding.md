# Encoding a Diophantine solution as a zero term

Fix an integer $k\ge 2$. Given $p\in\mathbb Z[X_1,\ldots,X_t]$, choose an integer $r\ge 1$ with $K=k^r>t$. For $m\in\mathbb N_0$ put $z=(m)_K$ and

$$
h_p(m)=p\bigl(|z|_1,\ldots,|z|_t\bigr).
$$

One can construct an integer linear representation in base $k$ for $h_p$. It has a zero term if and only if $p$ has a zero in $\mathbb N_0^t$.

The digit-count construction gives regularity in base $K$, and the power-of-the-base result used by Krenn and Shallit gives regularity in base $k$. Every digit-count tuple is nonnegative. Conversely, to realize $(x_1,\ldots,x_t)$, concatenate $x_1$ copies of digit $1$, then $x_2$ copies of digit $2$, and so on through digit $t$. These are all nonzero digits, so the word is canonical; for the all-zero tuple it is the empty word, representing $m=0$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Digit counts in a canonical expansion](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)

## Proof depends on

- [Polynomials in digit counts are effectively $k$-regular](digit-count-polynomials.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), Remark 1.1 and §4.2, proofs of Theorems I, J and L (the unsquared polynomial in Theorem J; passage from $k^r$ to $k$ as in Theorem I).
