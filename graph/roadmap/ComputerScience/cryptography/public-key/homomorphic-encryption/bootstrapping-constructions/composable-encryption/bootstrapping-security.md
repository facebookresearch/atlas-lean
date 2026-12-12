# Security of bootstrapping with an encrypted key encoding

Let $\psi:K\to M^k$ be the injective secret-key encoding of Micciancio's bootstrapping construction, where $K$ is the secret-key space and $M$ is the message space. Let the base scheme be valid and homomorphically correct for supported descriptions of the construction's augmented decryption functions $M^k\to M$. If the base scheme is $\psi$-circular IND-CPA secure, then the bootstrapped scheme is IND-CPA secure. For the additional conclusion that the bootstrapped scheme is itself $\psi$-circular IND-CPA secure, Micciancio assumes security of the base scheme in the presence of multiple encryptions of the encoded secret key (Theorem 6, footnote 16).

## Proof sketch

In the ordinary IND-CPA game for the bootstrapped scheme, the public key already includes one fresh componentwise encryption of $\psi(sk)$. The challenge still uses the original encryption algorithm, so this is exactly the circular IND-CPA game for the base scheme. In the circular game for the bootstrapped scheme a second encryption is supplied. Both use the same underlying public key, but randomized encryption need not give the same ciphertext twice; the multiple-encryption hypothesis covers this game.

## Depends on

- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md)
- [Bootstrapped evaluation on an encrypted key encoding](bootstrapped-evaluation.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2.1, Definition 3, p. 8; §4, Definition 10 and the security part of Theorem 6 with footnote 16, pp. 16–17.
