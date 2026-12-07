# Key recovery versus PRP security for the identity blockcipher

Define the blockcipher $E:\{0,1\}^k\times\{0,1\}^\ell\to\{0,1\}^\ell$ by $E_K(x)=x$ for all $k$-bit keys $K$ and all $\ell$-bit inputs $x$.

1. Every key-recovery adversary $B$ against $E$ has $P_{\mathrm{rec}}(B,E)=2^{-k}$, regardless of its running time and number of queries.
2. The adversary $A$ that queries its oracle $g$ once, at $0^\ell$, and returns one exactly when $g(0^\ell)=0^\ell$ has PRP advantage $1-2^{-\ell}$ against $E$.

## Depends on

- [Key-recovery experiment](key-recovery-game.md)
- [PRP advantage](../../../pseudorandomness-and-block-ciphers/pseudorandom-permutations/prp-advantage.md)

## Proof depends on

- [Testing a uniform sample](../win-prob-map-uniform.md)

## Sources

- [Bellare and Rogaway, *Introduction to Modern Cryptography*, May 11, 2005](https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf), §4.7, Example 4.15, with Definition 4.12 for the kr-advantage.
- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6](https://toc.cryptobook.us/book.pdf), §4.7.2, remark after Attack Game 4.4 (the constant block cipher $E(k,x)=x$, in words).
