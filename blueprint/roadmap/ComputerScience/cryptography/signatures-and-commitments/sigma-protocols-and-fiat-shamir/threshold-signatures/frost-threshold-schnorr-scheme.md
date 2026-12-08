# FROST two-round threshold Schnorr signature protocol

FROST achieves two-round concurrent threshold Schnorr signing by committing to nonce pairs $(D_i, E_i)$ and binding each signer's effective nonce $D_i E_i^{\rho_i}$ to the message and full commitment list via a hash-derived binding factor $\rho_i$.

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with generator $g$, let $1 \le t \le n < q$, and let $H_1, H_2 : \{0, 1\}^* \to \mathbb{F}_q$ be domain-separated hash functions modeled as random oracles. Suppose signers hold Shamir secret shares $s_i = f(i) \in \mathbb{F}_q$ of degree $t - 1$ for group public key $Y = g^{f(0)}$ with verification shares $Y_i = g^{s_i}$. The *FROST (Flexible Round-Optimized Schnorr Threshold)* signing protocol on message $m$ for a $t$-signer set $S \subseteq \{1, \dots, n\}$ proceeds in two rounds:

- **Round 1 (Preprocess/Commit).** Each signer $i \in S$ samples independent uniform nonces $d_i, e_i \leftarrow \mathbb{F}_q^\times$ and publishes the commitment pair $(D_i, E_i) = (g^{d_i}, g^{e_i})$, forming the ordered list $B = \{(i, D_i, E_i)\}_{i \in S}$.
- **Round 2 (Sign).** Every $i \in S$ computes binding factors $\rho_j = H_1(j, m, B)$ for all $j \in S$, the group commitment and Fiat–Shamir challenge

$$
R = \prod_{j \in S} D_j E_j^{\rho_j}, \qquad c = H_2(R, Y, m),
$$

and outputs the partial response

$$
z_i = d_i + e_i \rho_i + \lambda_{i, S} s_i c \bmod q,
$$

where $\lambda_{i, S}$ is party $i$'s Lagrange coefficient at $0$ for $S$.
- **Aggregation and verification.** The coordinator checks each partial share via $g^{z_i} = D_i E_i^{\rho_i} Y_i^{\lambda_{i, S} c}$ and outputs $(R, z)$ with $z = \sum_{i \in S} z_i \bmod q$, which verifies under standard Schnorr verification $g^z = R Y^c$.


Bellare, Crites, Komlo, Maller, Tessaro and Zhu (CRYPTO 2022, Section 4.1, Fig. 6) analyse two variants that differ in the binding hash. **FROST1** uses a binding factor per signer, $\rho_i = h_1(vk, \mathrm{lr}, i)$, computed from the group public key $vk$ and the leader request $\mathrm{lr}$; **FROST2** uses one binding factor $\rho = h_1(vk, \mathrm{lr})$ shared by all signers. In FROST, $\mathrm{lr}$ carries $m$, $S$ and the commitment list $B$. In both, the challenge is $c = h_2(vk, m, R)$. The per-signer $\rho_j = H_1(j, m, B)$ above, from Komlo and Goldberg, is FROST1 without $vk$ in the binding hash.
## Depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [ROS concurrent forging attack on naive two-round threshold Schnorr](ros-wagner-attack-on-naive-threshold-schnorr.md)
- [Schnorr's protocol is a proof of knowledge of discrete logarithms](../schnorr-and-chaum-pedersen-protocols/schnorr-proof-of-knowledge.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Proof depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [Schnorr's protocol is a proof of knowledge of discrete logarithms](../schnorr-and-chaum-pedersen-protocols/schnorr-proof-of-knowledge.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Sources

- C. Komlo and I. Goldberg, "FROST: Flexible Round-Optimized Schnorr Threshold Signatures", *SAC 2020*, LNCS 12804, Section 5 ([DOI 10.1007/978-3-030-81652-0_2](https://doi.org/10.1007/978-3-030-81652-0_2)).
- D. Connolly, C. Komlo, I. Goldberg, and C. A. Wood, *The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round Schnorr Signatures*, IRTF RFC 9591, June 2024, Section 5 ([rfc-editor.org/rfc/rfc9591](https://www.rfc-editor.org/rfc/rfc9591.html)).
