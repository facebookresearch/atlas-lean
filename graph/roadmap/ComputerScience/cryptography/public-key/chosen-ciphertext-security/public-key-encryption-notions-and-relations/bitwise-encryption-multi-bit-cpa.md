# Bitwise encryption of multi-bit messages from single-bit CPA security

For each natural security parameter $n$, let $E_n$ be a [public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md) for bits. Its encryption is a deterministic function of the public key, bit and coin, with the coin drawn from the same probability mass function for every key and bit at that $n$. The encryption and adversary coin types are nonempty. Encrypt a word of natural length $\ell(n)$ independently in each coordinate under one public key.

At each $n$, every word adversary in the [public-key eavesdropping experiment](../../../security-games/generic-security-games/pub-cpa-game.md) has advantage at most $2\ell(n)$ times the single-bit advantage of one of the two reductions defined by the theorem. The choice of reduction can depend on $n$ and the adversary. At length zero both possible plaintexts are the empty word, so the advantage is zero.

Suppose $\ell(n)\le n^d$ eventually for some natural $d$. If **both** reductions of every admissible word-adversary family are admissible in the single-bit game, single-bit [CPA security](../../../security-games/asymptotic-security/pub-cpasecure.md) for that class implies CPA security for the word schemes against the admissible word families. The statement does not assume a running-time model or prove that the reductions meet a particular cost bound.

## Proof sketch

The proof applies the [hybrid argument](../../../security-games/games-and-advantages/advantage-le-sum.md) from each word to the all-zero word, using one coordinate per step. The two telescoping bounds together yield the $2\ell(n)$ factor; for the asymptotic claim the proof bounds word advantage by $\ell(n)$ times the sum of the two single-bit advantages. The source's direct sequence-to-sequence hybrid is a distinct argument and is not the bound being stated here.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, §11.3.2, Theorem 11.1 and its proof (direct hybrid between sequences under one public key).
- C. Gentry, *A Fully Homomorphic Encryption Scheme*, Stanford University, 2009, p. 9 (the hybrid to encryptions of zero).
- S. Goldwasser and S. Micali, "Probabilistic Encryption", Journal of Computer and System Sciences 28(2), 1984.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
