# Binomial modes of the cosine-power kernel

For $n\ge1$, the normalized kernel $K_n$ has the finite expansion

$$
K_n(x)=\sum_{k=-n}^n a_{n,k}e^{ikx},\qquad
a_{n,k}=2^{-n}c_n\binom{2n}{n+k}.
$$

These are the coefficients of the unnormalized exponential functions $e^{ikx}$.

## Depends on

- [Normalized powers of one plus cosine](normalized-powers-of-one-plus-cosine.md)

## Proof depends on

- [Binomial theorem divided by a factorial](../../../../Combinatorics/stirling-bell-eulerian/generalized-stirling-numbers/stirling-matrices/add-pow-div-factorial.md)
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): applying the complex action of a rotation to $1$ at $x$ and $-x$ gives $2\cos x=e^{ix}+e^{-ix}$.

## Expansion

Supply the finite binomial expansion and reindexing that yield the coefficient of each mode in the display following (7.8), p. 152.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=5), World Scientific, §7.1, Theorem 7.3, p. 152, finite expansion and binomial coefficients immediately following (7.8).
