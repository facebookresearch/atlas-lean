# Compact proofs of retrievability (PoR) for cloud storage

A proof of retrievability (PoR) lets a storage server convince a client via an $O(\lambda)$-bit challenge-response audit that an outsourced file $M$ is intact: any cheating server that passes verification with probability above a threshold $\varepsilon$ allows an efficient extractor to recover the entire file $M$.

Let $M \in \mathbb{F}_p^{n \times s}$ be a file encoded by an erasure code into $n$ blocks $m_1, \dots, m_n \in \mathbb{F}_p^s$ (so any $(1 - \delta)n$ blocks suffice to recover $M$). A **proof of retrievability (PoR)** scheme consists of $(\mathsf{KeyGen}, \mathsf{Store}, \mathsf{Audit})$ where $\mathsf{Store}(\mathrm{sk}, M) \to (M^*, \tau)$ encodes and authenticates the file on the server, and $\mathsf{Audit}$ is an interactive challenge-response protocol between verifier $V$ and prover $P$ returning $\mathsf{accept}$ or $\mathsf{reject}$.

**Shacham–Waters Compact PoR (Private and Public Verification):**
1. **Private verification (PRF-based homomorphic authenticators):** For each block $i \in \{1, \dots, n\}$, store an authentication tag $\sigma_i = f_k(i) + \sum_{j=1}^s \alpha_j m_{i, j} \bmod p$ (where $f_k$ is a PRF and $\alpha_1, \dots, \alpha_s \leftarrow \mathbb{F}_p$ are secret). On a random challenge $Q = \{(i_r, \nu_r)\}_{r=1}^\ell$ ($\ell = O(\lambda)$), the server returns the aggregated block $\mu_j = \sum_r \nu_r m_{i_r, j} \bmod p$ and aggregated tag $\sigma = \sum_r \nu_r \sigma_{i_r} \bmod p$; the verifier accepts iff $\sigma = \sum_r \nu_r f_k(i_r) + \sum_{j=1}^s \alpha_j \mu_j \pmod{p}$.
2. **Public verification (BLS pairing-based authenticators):** In a bilinear group $(G, G_T, e)$ of prime order $p$, tags take the form $\sigma_i = \bigl(H(i) \prod_{j=1}^s u_j^{m_{i,j}}\bigr)^x \in G$, enabling public third-party auditing under the CDH assumption in the random oracle model.

**Theorem (Shacham–Waters):** If a cheating prover $P^*$ passes $\mathsf{Audit}$ with non-negligible probability $\varepsilon$ exceeding the soundness error $O((1 - \delta)^\ell + 1/p)$, then a polynomial-time extractor with rewinding oracle access to $P^*$ recovers at least $(1 - \delta)n$ valid blocks and hence the entire original file $M$, with communication complexity $O(s + \lambda)$ independent of the file size $n$.

## Depends on

- [Bilinear groups](../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)
- [Searchable symmetric encryption (SSE) and adaptive leakage-profile security](searchable-symmetric-encryption.md)

## Proof depends on

- [Bilinear groups](../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)

## Expansion

Break down into: (1) unforgeability of aggregated linear authenticators (reducing a forged $(\mu, \sigma)$ to PRF security in the private setting or CDH in the BLS public setting); (2) linear-algebraic extraction of $(1 - \delta)n$ linearly independent challenge equations via rewinding $P^*$ when its acceptance probability exceeds $(1 - \delta)^\ell$; (3) erasure-code decoding recovering $M$ from any $(1 - \delta)n$ recovered blocks.

## Sources

- H. Shacham and B. Waters, "Compact proofs of retrievability", *Journal of Cryptology* **26** (2013), 442–483, [doi:10.1007/s00145-012-9129-2](https://doi.org/10.1007/s00145-012-9129-2) (originally ASIACRYPT 2008), Theorems 4.2 and 4.4.
- A. Juels and B. S. Kaliski, "PORs: proofs of retrievability for large files", in *ACM CCS 2007*, ACM, 2007, pp. 584–597, [doi:10.1145/1315245.1315317](https://doi.org/10.1145/1315245.1315317).
