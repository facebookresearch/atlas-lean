# Galois search-to-decision reduction for Ring-LWE at unramified moduli

For any Galois number field $K/\mathbb{Q}$ of degree $n$ and any unramified prime modulus $q$ of residue degree $f$, Search-RLWE reduces to Decision-RLWE in time polynomial in $n$ and $q^f$ via transitive Galois action on the prime ideals above $q$.

Let $K/\mathbb{Q}$ be a Galois number field of degree $n$ with Galois group $G = \operatorname{Gal}(K/\mathbb{Q})$, and let $q$ be a rational prime unramified in $K$, factoring as $q\mathcal{O}_K = \mathfrak{q}_1 \cdots \mathfrak{q}_g$ where each prime ideal $\mathfrak{q}_i$ has residue degree $f = n / g$ ($\mathcal{O}_K / \mathfrak{q}_i \cong \mathbb{F}_{q^f}$).

Let $\chi$ be a $G$-invariant error distribution on $K_\mathbb{R}$ (such as a spherical Gaussian in the canonical embedding). Then there is a randomized polynomial-time (in $n$, $q^f$, and $\log(1/\delta)$) reduction from **Search-RLWE** over $(\mathcal{O}_K, q, \chi)$ to **Decision-RLWE** over $(\mathcal{O}_K, q, \chi)$:

1. **Hybrid randomization over prime ideals:** For each $i \in \{1, \dots, g\}$, given a guess $w \in \mathcal{O}_K / \mathfrak{q}_i \cong \mathbb{F}_{q^f}$ for $s \bmod \mathfrak{q}_i$, construct modified samples by adding random elements drawn uniformly from $\mathfrak{q}_i$-cosets to randomize coordinates at $\mathfrak{q}_1, \dots, \mathfrak{q}_{i-1}$ while testing consistency at $\mathfrak{q}_i$.
2. **Transitive Galois step:** Because $G = \operatorname{Gal}(K/\mathbb{Q})$ acts transitively on $\{\mathfrak{q}_1, \dots, \mathfrak{q}_g\}$ and preserves $\chi$, any distinguishing advantage on the full Decision-RLWE distribution translates to a distinguishing advantage on the $\mathfrak{q}_i$-hybrid for every $i$, allowing recovery of $s \bmod \mathfrak{q}_i$ in $q^f$ trials per factor and reconstruction of $s \in \mathcal{O}_K / q\mathcal{O}_K$ by the Chinese Remainder Theorem.

This extends the Lyubashevsky–Peikert–Regev cyclotomic search-to-decision reduction from totally split primes ($f = 1$) to arbitrary unramified primes ($f \ge 1$) in arbitrary Galois fields.

## Depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)
- [Search-to-decision reduction for LWE with prime modulus](../../public-key/lattice-and-code-based-cryptography/lattice-problems/lwe-search-to-decision.md)

## Proof depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)
- [Search-to-decision reduction for LWE with prime modulus](../../public-key/lattice-and-code-based-cryptography/lattice-problems/lwe-search-to-decision.md)

## Expansion

Break down into: (1) CRT decomposition $\mathcal{O}_K/q\mathcal{O}_K \cong \prod_{i=1}^g \mathcal{O}_K/\mathfrak{q}_i$ and $G$-transitivity on prime ideals above $q$; (2) hybrid distributions $H_0, \dots, H_g$ randomizing the first $i$ CRT factors while preserving the RLWE distribution on the remaining factors; (3) rerandomization of secret guesses $w \in \mathbb{F}_{q^f}$ and amplification from non-negligible distinguishing advantage to exact secret recovery.

## Sources

- V. Lyubashevsky, C. Peikert, and O. Regev, "On ideal lattices and learning with errors over rings", *Journal of the ACM* **60** (2013), Article 43, [doi:10.1145/2535925](https://doi.org/10.1145/2535925), Section 5.
- H. Chen, K. Lauter, and K. E. Stange, "Attacks on the Search-RLWE problem with small errors", *SIAM Journal on Applied Algebra and Geometry* **1** (2017), 665–682, [doi:10.1137/16M1096566](https://doi.org/10.1137/16M1096566), Section 3 (Theorem 3.2).
