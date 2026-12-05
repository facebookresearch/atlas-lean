# Robustness and unforgeability of threshold BLS signatures

With trusted-dealer key generation, threshold BLS is perfectly correct, non-interactively robust against invalid partial signatures, and TS-UF-0 unforgeable in the ROM under Gap Diffie–Hellman (co-CDH).

Consider $(t, n)$-threshold BLS with trusted-dealer Shamir key generation over a prime-order bilinear group $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ of order $q$ with $1 \le t \le n < q$ and random oracle $H : \{0, 1\}^* \to \mathbb{G}_1$.

**Theorem (Boldyreva).**

1. (*Correctness and robustness*) For every $t$-element subset $S \subseteq \{1, \dots, n\}$ of valid partial signatures passing $e(\sigma_i, g_2) = e(H(m), vk_i)$, the combined signature satisfies $\sigma = H(m)^\alpha$, matching the unique standard BLS signature on $m$. Malicious partial signatures are detected and filtered individually without interaction.
2. (*TS-UF-0 unforgeability under GDH*) Under the Gap Diffie–Hellman (co-CDH in bilinear groups) assumption in the ROM, $(t, n)$-threshold BLS with trusted-dealer key generation is TS-UF-0 unforgeable against any static adversary corrupting up to $t - 1$ signers, reducing directly to single-signer BLS with no extra degradation in $n$ or $t$ (Bellare et al. 2022 additionally analyze TS-UF-1 security under a CDH variant).

## Proof sketch

For correctness and robustness, non-degeneracy of the pairing implies $e(\sigma_i, g_2) = e(H(m), g_2^{s_i})$ if and only if $\sigma_i = H(m)^{s_i}$; Lagrange interpolation in the exponent gives

$$
\prod_{i \in S} H(m)^{s_i \lambda_{i, S}} = H(m)^{\sum_{i \in S} \lambda_{i, S} f(i)} = H(m)^{f(0)} = H(m)^\alpha.
$$

For unforgeability, given a single-signer BLS challenge key $pk = g_2^\alpha$ and signing oracle, sample uniform shares $\{s_i\}_{i \in C}$ for the $t - 1$ corrupted parties $C$, compute all honest verification shares $vk_j = g_2^{f(j)}$ via Lagrange interpolation in the exponent from $pk$ and $\{g_2^{s_i}\}_{i \in C}$, and simulate any honest party $P_j$'s partial signature on $m$ from the single-signer BLS oracle answer $\sigma = H(m)^\alpha$ via

$$
\sigma_j = \sigma^{\lambda_{0, \{0\} \cup C}(j)} \prod_{i \in C} H(m)^{s_i \lambda_{i, \{0\} \cup C}(j)}.
$$

Any threshold forgery $(m^*, \sigma^*)$ is directly a valid single-signer BLS forgery.

## Depends on

- [Boldyreva's threshold BLS signature scheme](threshold-bls-signature-scheme.md)
- [BLS signatures are strongly unforgeable in the random oracle model](../../../public-key/rsa-cryptosystem/rsa-attacks-and-reductions/bls-signature-security.md)

## Proof depends on

- [Boldyreva's threshold BLS signature scheme](threshold-bls-signature-scheme.md)
- [BLS signatures are strongly unforgeable in the random oracle model](../../../public-key/rsa-cryptosystem/rsa-attacks-and-reductions/bls-signature-security.md)
- [Lagrange interpolation in the exponent](../../../public-key/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)
- [Linearity, multiplicativity and privacy of Shamir sharing](../../secure-multiparty-computation/secret-sharing-schemes/shamir-sharing-properties.md)

## Sources

- A. Boldyreva, "Threshold Signatures, Multisignatures and Blind Signatures Based on the Gap-Diffie-Hellman-Group Signature Scheme", *PKC 2003*, LNCS 2567, Theorem 3.1 ([DOI 10.1007/3-540-36288-6_3](https://doi.org/10.1007/3-540-36288-6_3)).
- M. Bellare, E. Crites, C. Komlo, M. Maller, S. Tessaro, and C. Zhu, "Better than Advertised Security for Non-Interactive Threshold Signatures", *CRYPTO 2022* ([IACR CryptoDB 32268](https://iacr.org/cryptodb/data/paper.php?pubkey=32268)).
