# Encoding Diophantine zeros in a regular sequence

Fix $k\ge 2$ and an integer polynomial $p$ in $t\ge 1$ variables. Choose $r\ge 1$ with $K=k^r>t+1$. For $z=(n)_K$, the standard expansion (empty at zero), put

$$
q_p(n)=p(|z|_1,\ldots,|z|_t)^2\,(|z|_{t+1}+1).
$$

This is an effectively constructible, nonnegative integer-valued $k$-regular sequence. If $p$ has a zero in $\mathbb N_0^t$, then $q_p(n)=0$ for infinitely many $n$. If $p$ has no such zero, then $q_p(n)\ge 1$ for every $n$.

## Depends on

- [Digit count](../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)
- [Regular integer sequences](is-kregular-sequence.md)

## Proof depends on

- [Polynomials in digit counts are regular sequences](digit-count-polynomials.md)
- [Passing from a power of the base to the base](power-base-descent.md)

## Proof outline

The formula is a polynomial in base-$K$ digit counts; passing from $K$ to $k$ changes the representation, not the values. For a root $(x_1,\ldots,x_t)$, use the digit word $1^{x_1}\cdots t^{x_t}(t+1)^m$ for each $m\ge 1$, with exponents denoting repetition. These are distinct standard expansions, even for the all-zero root, and their first $t$ digit counts are the same. Conversely, without a root, the polynomial value on every count tuple is a nonzero integer. Its square and the last factor are then both at least one.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), Remark 1.1 and the claim in the proof of Theorem B; $q_p$ is the digit-count factor in that proof and in the proof of Corollary C.
