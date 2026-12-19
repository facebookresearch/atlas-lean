# Chosen-ciphertext security from identity-based encryption

Canetti, Halevi and Katz showed how to turn any selectively secure identity-based encryption scheme, together with a strongly unforgeable one-time signature, into chosen-ciphertext-secure public-key encryption.

**Theorem (Canetti–Halevi–Katz, 2004).** Let $\mathcal{IBE}$ be an identity-based encryption scheme that is IND-sID-CPA secure (selective-identity chosen-plaintext security) for identities in $\{0,1\}^{\ell}$, and let $\mathcal{S}$ be a strongly unforgeable one-time signature scheme with verification keys in $\{0,1\}^{\ell}$. Define the public-key scheme with public key the master public key of $\mathcal{IBE}$, which encrypts $m$ by generating a fresh signing key pair $(\mathit{vk}, \mathit{sk})$, computing $c = \mathcal{IBE}.\mathrm{Enc}(\mathit{vk}, m)$ and $\sigma = \mathcal{S}.\mathrm{Sign}(\mathit{sk}, c)$, and outputting $(\mathit{vk}, c, \sigma)$; decryption verifies $\sigma$ and decrypts $c$ with the identity key for $\mathit{vk}$. Then the resulting scheme is IND-CCA2 secure. Moreover, the same transformation applied to a selectively secure binary-tree encryption scheme gives IND-CCA2 secure public-key encryption.

## Expansion

Given a CCA adversary, the reduction commits to the challenge verification key $\mathit{vk}^*$ as the selective target identity. It answers decryption queries with $\mathit{vk} \ne \mathit{vk}^*$ by requesting identity keys from the IBE challenger, and rejects queries with $\mathit{vk} = \mathit{vk}^*$; strong unforgeability of the one-time signature ensures the adversary cannot produce a valid new ciphertext with $\mathit{vk}^*$ except with negligible probability.

Key unstated prerequisites needed before this node is ready for formalization:

- Identity-based encryption and selective-identity CPA security.
- Strongly unforgeable one-time signatures.
- IND-CCA2 security of public-key encryption.

## Depends on

- [Identity-based encryption and its security notions](public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)

## Proof depends on

- [Identity-based encryption and its security notions](public-key-encryption-notions-and-relations/identity-based-encryption.md)

## Sources

- R. Canetti, S. Halevi and J. Katz, "Chosen-Ciphertext Security from Identity-Based Encryption", Advances in Cryptology – EUROCRYPT 2004, LNCS 3027, 207–222, [https://doi.org/10.1007/978-3-540-24676-3_13](https://doi.org/10.1007/978-3-540-24676-3_13) (main theorem on the CCA transformation).
