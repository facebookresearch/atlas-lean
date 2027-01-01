# CPA security with plaintext integrity does not give CCA security or ciphertext integrity

If a CPA-secure cipher with plaintext integrity exists, then there is a CPA-secure cipher with plaintext integrity that is neither CCA secure nor has ciphertext integrity: modify such a cipher so that decryption ignores a trailing ciphertext bit.

## Proof sketch

Flipping the ignored bit produces a fresh ciphertext of a queried message: it breaks CCA security and ciphertext integrity but not plaintext integrity.

## Depends on

- [Plaintext integrity (fresh-message unforgeability)](plaintext-integrity.md)
- [CCA indistinguishability experiment](../../security-games/generic-security-games/cca-game.md)
- [Ciphertext integrity](../../security-games/generic-security-games/ctxt-game.md)
- [Multi-challenge left-or-right CPA experiment](lr-cpa-exp.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)

## Sources

- M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm", Advances in Cryptology (ASIACRYPT 2000), LNCS 1976, 2000.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.

The places of this result in the two sources are not located yet; they are left for a comparison with the sources rather than guessed.
