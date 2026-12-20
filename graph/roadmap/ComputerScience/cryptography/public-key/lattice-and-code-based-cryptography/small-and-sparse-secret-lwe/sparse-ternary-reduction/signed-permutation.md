# A signed involution taking a sparse secret to its standard support

Let $1<k<n$ be integers. For every $z\in\{-1,0,1\}^n$ with exactly $k$ nonzero coordinates, one can compute in polynomial time in $n$ an integer signed permutation matrix $Z$ such that

$$
Z=Z^\top=Z^{-1},\qquad Zz=u,\qquad u=(\underbrace{1,\ldots,1}_{k},0,\ldots,0)^\top.
$$

A signed permutation matrix has one nonzero entry, equal to $1$ or $-1$, in each row and column.

## Proof sketch

Pair each nonzero coordinate outside the first $k$ positions with a zero inside them. Use a transposition signed by the nonzero entry on each pair. At a nonzero position already inside the first $k$, multiply by its sign; leave the remaining zero positions fixed. These disjoint signed transpositions and diagonal signs give the required involution.

## Depends on

- [Integer Weight](../integer-weight.md)

## Proof depends on

None.

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, Definitions 10–11 and Lemma 12.
