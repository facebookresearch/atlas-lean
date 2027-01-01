# MAC-then-encrypt need not be CCA secure

Assuming CPA-secure ciphers and strongly unforgeable MACs exist, there are a CPA-secure cipher and a strongly unforgeable MAC whose *MAC-then-encrypt* composition is not CCA secure, for example with a cipher whose decryption accepts several encodings of the same padded plaintext.

## Proof sketch

Re-encode the challenge's padding and query decryption.

## Depends on

- [CCA indistinguishability experiment](../../security-games/generic-security-games/cca-game.md)
- [Strong MAC forgery experiment](../../security-games/generic-security-games/mac-strong-game.md)
- [Multi-challenge left-or-right CPA experiment](lr-cpa-exp.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)

## Related results

- [MAC-then-encrypt has plaintext integrity](mac-then-encrypt-plaintext-integrity.md)

## Sources

- M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm", Advances in Cryptology (ASIACRYPT 2000), LNCS 1976, 2000.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.

The places of this result in the two sources are not located yet; they are left for a comparison with the sources rather than guessed.
