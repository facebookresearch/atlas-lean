# Correctness and concurrent unforgeability of FROST

FROST produces valid standard Schnorr signatures for every honest $t$-signer subset and achieves concurrent TS-SUF-2 (FROST2) and TS-SUF-3 (FROST1) strong unforgeability in the ROM under the OMDL assumption.

Consider $(t, n)$-threshold FROST over a cyclic group $\mathbb{G}$ of prime order $q$ with $1 \le t \le n < q$, trusted-dealer Shamir key generation, and domain-separated random oracles $h_1, h_2 : \{0, 1\}^* \to \mathbb{F}_q$, with FROST1 and FROST2 the variants of the linked scheme page (binding factors $h_1(vk, \mathrm{lr}, i)$ and $h_1(vk, \mathrm{lr})$, challenge $h_2(vk, m, R)$).

**Theorem (Bellare–Crites–Komlo–Maller–Tessaro–Zhu, Theorems 3 and 5).**

1. (*Correctness*) For any $t$-element subset $S \subseteq \{1, \dots, n\}$ of honest signers, the aggregated signature $(R, z)$ satisfies $g^z = R Y^c$ identically.
2. (*TS-SUF-2 security of FROST2*) For any static TS-SUF-2 adversary $\mathcal{A}$ corrupting at most $t - 1$ signers and making at most $q_s$ preprocessing queries and $q_h$ random-oracle queries, there exists an OMDL adversary $\mathcal{B}$ making at most $2 q_s + n$ challenge queries (with $Q = q_s + q_h + 1$) such that

$$
\mathrm{Adv}^{\mathrm{ts\text{-}suf\text{-}2}}_{\mathrm{FROST2}[\mathbb{G}]}(\mathcal{A}) \le \sqrt{Q \cdot \bigl(\mathrm{Adv}^{\mathrm{omdl}}_{\mathbb{G}}(\mathcal{B}) + 3 Q^2 / q\bigr)}.
$$

3. (*TS-SUF-3 security of FROST1*) For the per-signer-binding variant FROST1, an analogous OMDL reduction with at most $2 q_s + t$ challenge queries gives TS-SUF-3 security:

$$
\mathrm{Adv}^{\mathrm{ts\text{-}suf\text{-}3}}_{\mathrm{FROST1}[\mathbb{G}]}(\mathcal{A}) \le \sqrt{4 n Q \cdot \mathrm{Adv}^{\mathrm{omdl}}_{\mathbb{G}}(\mathcal{B}) + 6 Q / q}
$$

(while FROST2 is separated from TS-UF-3 and FROST1 from TS-UF-4).

## Proof sketch

For correctness, summing $z_i = d_i + e_i \rho_i + \lambda_{i, S} s_i c$ over $i \in S$ gives

$$
g^z = \prod_{i \in S} g^{d_i} (g^{e_i})^{\rho_i} g^{c \sum_{i \in S} \lambda_{i, S} f(i)} = R Y^c
$$

by Lagrange interpolation. For TS-SUF-2 security, the reduction embeds OMDL challenge elements into the honest verification shares and the two Round-1 nonces $(D_i, E_i)$ of each preprocessing query (at most $2 q_s + n$ challenges total), answering Round-2 partial-signing queries via the OMDL discrete-logarithm oracle on $D_i E_i^{\rho_i} Y_i^{\lambda_{i, S} c}$ (so the number of $\mathsf{DLog}$ calls stays strictly below the number of challenges). Applying a variant of the general forking lemma on the random-oracle challenge extracts the remaining discrete logarithm without an extra oracle call.

## Depends on

- [FROST two-round threshold Schnorr signature protocol](frost-threshold-schnorr-scheme.md)
- [One-more discrete logarithm (OMDL) and algebraic OMDL assumptions](one-more-discrete-logarithm-assumption.md)

## Proof depends on

- [FROST two-round threshold Schnorr signature protocol](frost-threshold-schnorr-scheme.md)
- [One-more discrete logarithm (OMDL) and algebraic OMDL assumptions](one-more-discrete-logarithm-assumption.md)
- [The general forking lemma](../random-oracle-signatures/general-forking-lemma.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)
- [Linearity, multiplicativity and privacy of Shamir sharing](../../../zero-knowledge-snarks-and-mpc/secure-multiparty-computation/secret-sharing-schemes/shamir-sharing-properties.md)

## Sources

- M. Bellare, E. Crites, C. Komlo, M. Maller, S. Tessaro, and C. Zhu, "Better than Advertised Security for Non-Interactive Threshold Signatures", *CRYPTO 2022*, Theorems 3 and 5 ([IACR CryptoDB 32268](https://iacr.org/cryptodb/data/paper.php?pubkey=32268)).
- C. Komlo and I. Goldberg, "FROST: Flexible Round-Optimized Schnorr Threshold Signatures", *SAC 2020*, LNCS 12804 ([DOI 10.1007/978-3-030-81652-0_2](https://doi.org/10.1007/978-3-030-81652-0_2)).
