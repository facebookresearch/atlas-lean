# Blind-guess baseline for key recovery

Let $K$ and $X$ be finite nonempty sets and $F:K\to\mathrm{Perm}(X)$. Take the coin space to be $K$. Define $A(r)$ to output $r$ without querying the oracle. In the key-recovery experiment,

$$
P_{\mathrm{rec}}(A,F)=1/\lvert K\rvert.
$$

The guess and the sampled key are independent and uniform. The formula includes a singleton key space (success one), and needs no hypothesis that different keys give different permutations.

## Depends on

- [Key-recovery experiment](key-recovery-game.md)

## Proof depends on

- [Key-recovery experiment](key-recovery-game.md)
- [Testing a uniform sample](../win-prob-map-uniform.md)

## Sources

- [Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12](https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf) (uniform key and success event).
- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6](https://toc.cryptobook.us/book.pdf), §4.1.1.3 (key guessing).
