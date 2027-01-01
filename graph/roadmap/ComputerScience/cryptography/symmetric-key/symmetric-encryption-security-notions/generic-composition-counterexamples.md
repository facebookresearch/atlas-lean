# Encrypt-and-MAC is not CPA secure

*Encrypt-and-MAC*, which outputs $E(k_e, m)$ together with a deterministic tag $S(k_m, m)$, is not CPA secure for any deterministic MAC that is unforgeable, provided the message space contains two distinct messages of equal length: equal messages produce equal tags, while unforgeability makes the tags of two distinct messages differ except with negligible probability.

## Proof sketch

Query the pair $(m, m)$ and then $(m, m')$ for distinct $m, m'$ of equal length in the left-or-right game, and compare the two tags.

## Depends on

- [Multi-challenge left-or-right CPA experiment](lr-cpa-exp.md)
- [Polynomial-query unforgeability of MACs](../../security-games/asymptotic-security/poly-query-macsecure.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)

## Related results

- [CPA security with plaintext integrity does not give CCA security or ciphertext integrity](cpa-security-with-plaintext-integrity-does-not-give-cca-security.md) and [MAC-then-encrypt need not be CCA secure](mac-then-encrypt-need-not-be-cca-secure.md), the other generic-composition counterexamples.
- By contrast, among the three composition paradigms named here, encrypt-and-MAC, MAC-then-encrypt and [encrypt-then-MAC](../encrypt-then-mac/scheme.md), the third has the positive results [Encrypt-then-MAC is CCA-secure](../encrypt-then-mac/cca-advantage-le.md) and [Encrypt-then-MAC has ciphertext integrity](../encrypt-then-mac/ctxt-advantage-le.md), under the hypotheses stated there: independent keys, an encryption scheme with explicit randomness that decrypts every encryption, and a deterministic MAC with canonical verification, with the bounds given on those pages (Katz and Lindell, Section 4.5).

## Sources

- M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm", Advances in Cryptology (ASIACRYPT 2000), LNCS 1976, 2000.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.

The places of this result in the two sources are not located yet; they are left for a comparison with the sources rather than guessed.
