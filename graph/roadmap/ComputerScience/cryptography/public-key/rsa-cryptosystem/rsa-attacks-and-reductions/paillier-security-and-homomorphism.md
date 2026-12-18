# Paillier encryption is IND-CPA under DCR, additively homomorphic, and not CCA secure

Let $N = pq$ for distinct odd primes $p$ and $q$ of the same bit length, the moduli of the [DCR assumption](decisional-composite-residuosity.md), and consider [Paillier encryption](paillier-encryption.md) with public key $N$ and secret key $\varphi(N)$. (a) For every such $N$ the scheme is correct, with no assumption: decryption with $\varphi(N)$ returns $m$ from every encryption of $m$. Separately, if the DCR assumption holds for a distribution of such moduli, the scheme with its modulus drawn from that distribution is semantically secure. (b) It is additively homomorphic: the product of encryptions of $m_1$ and $m_2$ modulo $N^2$ is an encryption of $m_1 + m_2 \bmod N$, and multiplying by a fresh encryption of $0$ makes it statistically indistinguishable from a fresh encryption. (c) Consequently it is not CCA secure.

## Proof sketch

(a) Under DCR, $r^N$ can be replaced by a uniform unit of $\mathbb{Z}_{N^2}^*$, which makes $(1+N)^m r^N$ uniform independently of $m$. (b) $(1+N)^{m_1} r_1^N (1+N)^{m_2} r_2^N = (1+N)^{m_1+m_2}(r_1r_2)^N$, and $(1+N)^N = 1 + N \cdot N = 1$ modulo $N^2$, so the exponent $m_1 + m_2$ may be reduced modulo $N$. (c) Maul the challenge by multiplying with an encryption of $1$ and ask for its decryption.

## Depends on

- [Paillier encryption](paillier-encryption.md)
- [Decisional composite residuosity (DCR) assumption](decisional-composite-residuosity.md)
- [Public-key eavesdropping experiment](../../../security-games/generic-security-games/pub-cpa-game.md)
- [Homomorphic encryption: correctness and compactness](../../homomorphic-encryption/homomorphic-encryption-correctness-and.md)

## Proof depends on

- [Correctness for the moduli of the DCR assumption](scheme-correct-of-prime-mul-prime.md): correctness in (a).
- [Powers of $1 + N$ modulo $N^2$](val-one-plus-n-pow.md): $(1 + N)^N = 1$ modulo $N^2$, which lets (b) reduce the exponent $m_1 + m_2$ modulo $N$.

## Sources

- P. Paillier, "Public-Key Cryptosystems Based on Composite Degree Residuosity Classes", Advances in Cryptology (EUROCRYPT 1999), LNCS 1592, 1999, pp. 223–238 (not read; unverified).
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020 (not read; unverified).
