# Exact-key recovery and distinguishing for the identity cipher

Let $K,X$ be finite nonempty sets. Fix the family $F:K\to\mathrm{Perm}(X)$ with $F_k(x)=x$ for all $k,x$. Compare the following two experiments with the same family.

1. For every finite nonempty coin set $R$ and every terminating key-recovery strategy $A$ with independent uniform coins in $R$, $P_{\mathrm{rec}}(A,F)=1/\lvert K\rvert$, with no restriction on its number of forward queries.
2. Fix any $x_0\in X$. The deterministic test which queries $x_0$ once and returns one exactly when the answer equals $x_0$ has acceptance probabilities one against $F_k$ (uniform $k$) and $1/\lvert X\rvert$ against a uniform permutation. Its acceptance gap is $1-1/\lvert X\rvert$.

In particular the gap is zero on a singleton block space. For at least two blocks it is at least one half, even if many keys describe exactly the same permutation.

## Depends on

- [Key-recovery experiment](key-recovery-game.md)
- [PRP advantage](../../../symmetric-key/pseudorandom-permutations/prp-advantage.md)

## Proof depends on

- [Key-recovery experiment](key-recovery-game.md)
- [PRP advantage](../../../symmetric-key/pseudorandom-permutations/prp-advantage.md)
- [Testing a uniform sample](../win-prob-map-uniform.md)

## Sources

- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6](https://toc.cryptobook.us/book.pdf), §4.7.2, remark after Attack Game 4.4 (the identity family).
- [Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12](https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf) and §4.4 (key recovery and the uniform-permutation experiment); the stated gap specializes the two acceptance probabilities to a fixed point.
