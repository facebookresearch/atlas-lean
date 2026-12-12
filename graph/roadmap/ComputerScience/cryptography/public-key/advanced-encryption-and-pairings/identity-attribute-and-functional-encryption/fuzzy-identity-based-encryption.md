# Sahai–Waters fuzzy identity-based encryption

Sahai and Waters introduced fuzzy identity-based encryption, in which a key for an attribute set decrypts ciphertexts for sets overlapping it in at least $d$ attributes, and proved it collusion resistant and selectively secure.

**Theorem (Sahai–Waters, 2005).** Fix a universe $\mathcal{U}$ of attributes and a threshold $d \ge 1$. There is a fuzzy identity-based encryption scheme over a symmetric prime-order bilinear group in which a ciphertext is associated with an attribute set $\omega' \subseteq \mathcal{U}$ and a secret key with an attribute set $\omega \subseteq \mathcal{U}$, and decryption succeeds if and only if $\lvert \omega \cap \omega' \rvert \ge d$. The scheme is selectively secure (the target set $\omega'$ is announced before the public parameters) against adversaries that may obtain keys for any sets $\omega$ with $\lvert \omega \cap \omega' \rvert < d$, even colluding, under the decisional bilinear Diffie–Hellman assumption (or the decisional modified BDH assumption for the first construction). Keys use degree-$(d-1)$ polynomials, so shares of different keys cannot be combined.

## Expansion

Each key generation chooses a fresh random polynomial $q$ of degree $d - 1$ with $q(0) = \alpha$ and gives one component per attribute encoding $q(i)$ in the exponent; decryption interpolates $e(g,g)^{\alpha s}$ in the exponent from any $d$ matching attributes using Lagrange coefficients. Collusion resistance holds because different keys use independent polynomials. The security reduction embeds the DBDH instance in the components for attributes in $\omega'$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bilinear groups and the decisional bilinear Diffie–Hellman assumption.
- Shamir threshold secret sharing and Lagrange interpolation in the exponent.
- Selective security of identity-based encryption.

## Depends on

- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)
- [Shamir threshold secret sharing](../../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Sources

- A. Sahai and B. Waters, "Fuzzy Identity-Based Encryption", Advances in Cryptology – EUROCRYPT 2005, LNCS 3494, 457–473, [https://doi.org/10.1007/11426639_27](https://doi.org/10.1007/11426639_27) (main construction and security theorems).
