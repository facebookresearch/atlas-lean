# Subfield vulnerability and chi-squared attack on Galois Search-RLWE

For non-dual Search-RLWE over a Galois number field $K$ with an unramified prime modulus $q$ of residue degree $f$, mapping samples into $\mathcal{O}_K / \mathfrak{q} \cong \mathbb{F}_{q^f}$ and applying a $\chi^2$ test against a proper subfield detects small-error secrets in time $O(n\, q^{2f})$.

Let $K/\mathbb{Q}$ be a Galois number field of degree $n$, let $q$ be an unramified rational prime factoring in $\mathcal{O}_K$ into $g$ prime ideals $\mathfrak{q}_1, \dots, \mathfrak{q}_g$ of residue degree $f = n / g$ (so $\mathcal{O}_K / \mathfrak{q}_i \cong \mathbb{F}_{q^f}$), and suppose $\mathbb{F}_{q^f}$ contains a proper subfield $\mathbb{F}_{q^{f'}}$ ($f' \mid f$, $f' < f$) such that the reduction modulo $\mathfrak{q}_i$ of the narrow Ring-LWE error distribution is biased toward $\mathbb{F}_{q^{f'}}$ (the **subfield vulnerability**).

1. **$\chi^2$-statistical distinguisher:** For a fixed prime ideal $\mathfrak{q}$ above $q$ and each candidate guess $g \in \mathbb{F}_{q^f}$ for $s \bmod \mathfrak{q}$, evaluate the empirical frequency of $b - g a \bmod \mathfrak{q}$ falling inside $\mathbb{F}_{q^{f'}}$ across $M$ samples and apply Pearson's $\chi^2$ goodness-of-fit test against the uniform proportion $q^{f' - f}$. For narrow error widths satisfying the subfield bias condition, the true secret residue $s \bmod \mathfrak{q}$ is recovered with high probability using $M = O(q^{f})$ samples.
2. **Full secret recovery via Galois conjugates:** Iterating across all $g$ prime ideals $\mathfrak{q}_1, \dots, \mathfrak{q}_g$ above $q$ (or applying Galois automorphisms via the search-to-decision reduction) and lifting by the Chinese Remainder Theorem recovers the full Search-RLWE secret $s \in \mathcal{O}_K / q\mathcal{O}_K$ in time $O(n\, q^{2f})$.

## Depends on

- [Provably weak instances of Poly-LWE and Ring-LWE via ring homomorphisms](weak-instances-of-plwe-and-rlwe.md)
- [Galois search-to-decision reduction for Ring-LWE at unramified moduli](galois-rlwe-search-to-decision-reduction.md)

## Proof depends on

- [Provably weak instances of Poly-LWE and Ring-LWE via ring homomorphisms](weak-instances-of-plwe-and-rlwe.md)
- [Galois search-to-decision reduction for Ring-LWE at unramified moduli](galois-rlwe-search-to-decision-reduction.md)

## Expansion

Break down into: (1) CRT decomposition $\mathcal{O}_K / q\mathcal{O}_K \cong \prod_{i=1}^g \mathbb{F}_{q^f}$ for an unramified prime $q$ in a Galois field $K$; (2) characterization of when error reductions concentrate in a proper subfield $\mathbb{F}_{q^{f'}} \subsetneq \mathbb{F}_{q^f}$ (via Gauss-sum / trace bounds); (3) sample complexity and false-positive bound of the $\chi^2$ test over $q^f$ candidates.

## Sources

- H. Chen, K. Lauter, and K. E. Stange, "Attacks on the Search-RLWE problem with small errors", *SIAM Journal on Applied Algebra and Geometry* **1** (2017), 665–682, [doi:10.1137/16M1096566](https://doi.org/10.1137/16M1096566), Section 5 (Theorem 5.1 and Section 5.2).
- H. Chen, K. Lauter, and K. E. Stange, "Security considerations for Galois non-dual RLWE families", in *SAC 2016*, Lecture Notes in Computer Science 10532, Springer, 2017, pp. 443–462, [doi:10.1007/978-3-319-69453-5_24](https://doi.org/10.1007/978-3-319-69453-5_24).
