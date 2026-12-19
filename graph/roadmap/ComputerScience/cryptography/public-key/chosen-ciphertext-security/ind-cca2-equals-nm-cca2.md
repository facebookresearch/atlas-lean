# Relations among notions of public-key encryption security

Bellare, Desai, Pointcheval and Rogaway mapped the relations among indistinguishability and non-malleability under chosen-plaintext and chosen-ciphertext attacks; in particular IND-CCA2 and NM-CCA2 coincide.

**Theorem (Bellare–Desai–Pointcheval–Rogaway, 1998).** For public-key encryption schemes consider the six notions $\mathrm{GOAL}\text{-}\mathrm{ATK}$ with $\mathrm{GOAL} \in \{\mathrm{IND}, \mathrm{NM}\}$ (indistinguishability, non-malleability) and $\mathrm{ATK} \in \{\mathrm{CPA}, \mathrm{CCA1}, \mathrm{CCA2}\}$. Then: (a) $\mathrm{NM}\text{-}\mathrm{ATK}$ implies $\mathrm{IND}\text{-}\mathrm{ATK}$ for each $\mathrm{ATK}$, and a stronger attack implies the weaker one for each goal; (b) $\mathrm{IND}\text{-}\mathrm{CCA2}$ implies $\mathrm{NM}\text{-}\mathrm{CCA2}$, so the two are equivalent; (c) every other implication fails: assuming some scheme achieving the stronger notion exists, there are schemes meeting $\mathrm{IND}\text{-}\mathrm{CCA1}$ but not $\mathrm{NM}\text{-}\mathrm{CPA}$, meeting $\mathrm{NM}\text{-}\mathrm{CPA}$ but not $\mathrm{IND}\text{-}\mathrm{CCA1}$, and meeting $\mathrm{NM}\text{-}\mathrm{CCA1}$ but not $\mathrm{IND}\text{-}\mathrm{CCA2}$. In particular $\mathrm{NM}\text{-}\mathrm{CPA}$ and $\mathrm{IND}\text{-}\mathrm{CCA1}$ are incomparable.

## Expansion

Implications are proved by direct reductions; the key one, (b), uses the decryption oracle to decrypt the mauled ciphertexts output by a non-malleability adversary, which converts any meaningful relation between plaintexts into a distinguisher. Separations modify a scheme meeting the stronger notion so that it remains secure in one sense but fails another: for example, appending a component that lets a ciphertext be mauled predictably (breaking non-malleability) while keeping indistinguishability, or making decryption leak the secret key only on queries that cannot be made after the challenge.

Key unstated prerequisites needed before this node is ready for formalization:

- Formal definitions of IND and NM security under CPA, CCA1 and CCA2 attacks.
- The relation-based definition of non-malleability.
- Chosen-ciphertext security implies chosen-plaintext security.

## Depends on

- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)

## Proof depends on

- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)

## Sources

- M. Bellare, A. Desai, D. Pointcheval and P. Rogaway, "Relations among notions of security for public-key encryption schemes", Advances in Cryptology – CRYPTO 1998, LNCS 1462, 26–45, [https://doi.org/10.1007/bfb0055718](https://doi.org/10.1007/bfb0055718) (the relations theorems for IND and NM notions).
