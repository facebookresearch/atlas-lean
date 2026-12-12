# Key-policy attribute-based encryption for monotone access formulas

Goyal, Pandey, Sahai and Waters constructed collusion-resistant key-policy attribute-based encryption, where keys carry monotone access trees over attributes, selectively secure under decisional bilinear Diffie–Hellman.

**Theorem (Goyal–Pandey–Sahai–Waters, 2006).** There is a key-policy attribute-based encryption scheme over a symmetric prime-order bilinear group in which each ciphertext is labelled by a set $\gamma$ of attributes and each secret key embeds a monotone access tree $\mathcal{T}$ (threshold gates over attribute leaves), more generally any access structure given by a linear secret-sharing scheme; decryption succeeds if and only if $\gamma$ satisfies $\mathcal{T}$. The scheme is selectively secure in the sense that an adversary who announces a challenge set $\gamma^*$ in advance and obtains keys for any access structures not satisfied by $\gamma^*$ cannot distinguish encryptions of two chosen messages, assuming the decisional bilinear Diffie–Hellman problem is hard. Keys for different users are collusion resistant.

## Expansion

Key generation shares the master secret down the access tree with fresh random polynomials at each threshold gate and gives one group element per leaf; decryption recursively reconstructs, in the exponent of $e(g,g)^{s \alpha}$, the shares of satisfied gates by Lagrange interpolation. Collusion resistance follows from the fresh randomness in each key. The reduction programs the public parameters for attributes outside $\gamma^*$ so that every unsatisfying key can be simulated.

Key unstated prerequisites needed before this node is ready for formalization:

- Bilinear groups and the DBDH assumption.
- Monotone access structures and linear secret-sharing schemes.
- Selective security notions for attribute-based encryption.

## Depends on

- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Monotone span programs and linear secret sharing](../../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/monotone-span-programs.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)
- [Monotone span programs and linear secret sharing](../../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/monotone-span-programs.md)

## Sources

- V. Goyal, O. Pandey, A. Sahai and B. Waters, "Attribute-based encryption for fine-grained access control of encrypted data", Proc. 13th ACM CCS (2006), 89–98, [https://doi.org/10.1145/1180405.1180418](https://doi.org/10.1145/1180405.1180418) (main security theorem).
