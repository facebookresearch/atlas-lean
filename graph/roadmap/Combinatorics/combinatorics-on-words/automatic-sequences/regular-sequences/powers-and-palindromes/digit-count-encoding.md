# Encoding a polynomial zero by digit counts

Fix an integer $k\ge2$. Given $p\in\mathbb Z[X_1,\ldots,X_t]$, choose a positive integer $r$ such that $K=k^r>t+2$. Write $z=(n)_K$ for the standard base-$K$ expansion of $n$, with no leading zeros and with the empty word for $n=0$. Write $|z|_j$ for the number of occurrences of digit $j$. Sequence (4.1) of Krenn and Shallit is

$$
f(n)=p\bigl(|z|_1,\ldots,|z|_t\bigr)^2+\bigl(|z|_{t+1}-|z|_{t+2}\bigr)^2.
$$

This is an effectively constructible $k$-regular sequence over $\mathbb Z$. It has a zero term if and only if $p$ has a zero in $\mathbb N_0^t$.

## Why the encoding works

Digit counts are $K$-regular, and the polynomial and the two squares are formed by addition and termwise multiplication. Passing from $K=k^r$ back to $k$ preserves regularity. For $f(n)$ to vanish, both squares must vanish: the first $t$ counts solve the polynomial equation, and the last two counts agree. Conversely, given a solution $(x_1,\ldots,x_t)$, take a word containing $x_j$ copies of digit $j$ for each $1\le j\le t$, followed by one copy each of digits $t+1$ and $t+2$. It begins with a nonzero digit even when all $x_j$ vanish, so it represents an index at which both squares vanish.

## Depends on

- [$k$-regular sequence](../is-kregular-sequence.md)
- [Digit count](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)

## Proof depends on

- [Effective operations on regular sequences](effective-sequence-operations.md)
- [Polynomials in digit counts are regular sequences](../digit-count-polynomials.md)
- [Passing from a power of the base to the base](../power-base-descent.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.2, Remark 1.1, and §4.1, equation (4.1) and the proof of Theorem H.
