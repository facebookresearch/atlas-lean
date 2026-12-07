# Boldyreva's threshold BLS signature scheme

Threshold BLS distributes a BLS secret key via degree-$(t - 1)$ Shamir sharing so that partial signatures $\sigma_i = H(m)^{s_i}$ verify individually by pairings and combine non-interactively via Lagrange interpolation in the exponent.

Let $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ be a prime-order bilinear group of order $q$ with generators $g_1 \in \mathbb{G}_1$, $g_2 \in \mathbb{G}_2$, let $H : \{0, 1\}^* \to \mathbb{G}_1$ be a hash function modeled as a random oracle, and let $1 \le t \le n < q$. *Threshold BLS*, after Boldyreva (2003), who works in a single GDH group with GJKR distributed key generation, is defined here over a bilinear group by:

- $\mathsf{KeyGen}(t, n)$: sample a degree-$(t - 1)$ polynomial $f(X) = \alpha + \sum_{j=1}^{t-1} a_j X^j \in \mathbb{F}_q[X]$ (or via GJKR DKG), setting group public key $pk = g_2^\alpha$, secret shares $s_i = f(i) \in \mathbb{F}_q$, and public verification shares $vk_i = g_2^{s_i} \in \mathbb{G}_2$ for $1 \le i \le n$.
- $\mathsf{PartialSign}(s_i, m)$: output the single-round partial signature $\sigma_i = H(m)^{s_i} \in \mathbb{G}_1$.
- $\mathsf{PartialVerify}(vk_i, m, \sigma_i)$: accept if and only if $e(\sigma_i, g_2) = e(H(m), vk_i)$.
- $\mathsf{Combine}(S, \{\sigma_i\}_{i \in S})$: given any $t$-element subset $S \subseteq \{1, \dots, n\}$ of valid partial signatures, compute the Lagrange coefficients

$$
\lambda_{i, S} = \prod_{j \in S \setminus \{i\}} \frac{-j}{i - j} \bmod q
$$

and output the standard BLS signature $\sigma = \prod_{i \in S} \sigma_i^{\lambda_{i, S}} \in \mathbb{G}_1$, verified by $e(\sigma, g_2) = e(H(m), pk)$.

## Depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [BLS signatures](../../../public-key-encryption-and-key-exchange/rsa-cryptosystem/rsa-attacks-and-reductions/bls-signatures.md)
- [Bilinear groups](../../../lattice-post-quantum-and-advanced-encryption/advanced-encryption-and-pairings/bilinear-groups.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Proof depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [BLS signatures](../../../public-key-encryption-and-key-exchange/rsa-cryptosystem/rsa-attacks-and-reductions/bls-signatures.md)
- [Bilinear groups](../../../lattice-post-quantum-and-advanced-encryption/advanced-encryption-and-pairings/bilinear-groups.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Sources

- A. Boldyreva, "Threshold Signatures, Multisignatures and Blind Signatures Based on the Gap-Diffie-Hellman-Group Signature Scheme", *PKC 2003*, LNCS 2567, Section 3.1 ([DOI 10.1007/3-540-36288-6_3](https://doi.org/10.1007/3-540-36288-6_3)).
