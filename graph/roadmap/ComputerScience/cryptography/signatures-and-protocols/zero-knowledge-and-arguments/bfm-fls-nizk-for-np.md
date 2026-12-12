# Blum–Feldman–Micali and Feige–Lapidot–Shamir theorem: NIZK proofs for all of NP in the CRS model

With a shared uniformly random Common Reference String (CRS), interaction is completely unnecessary for zero knowledge: assuming trapdoor permutations, every language in $\mathsf{NP}$ admits a Non-Interactive Zero-Knowledge (NIZK) proof system.

**Theorem (Blum, Feldman, and Micali, 1988; Feige, Lapidot, and Shamir, 1999).** Assuming the existence of a family of enhanced trapdoor permutations, every language $L \in \mathsf{NP}$ admits a multi-theorem Non-Interactive Zero-Knowledge (NIZK) proof system $(P, V)$ in the Common Reference String model: given a shared uniform random string $\sigma \in \{0, 1\}^{\mathrm{poly}(n)}$, the prover outputs a single proof $\pi = P(x, w, \sigma)$ that satisfies:

1. (**Completeness**) For every $(x, w) \in R_L$, $V(x, \sigma, P(x, w, \sigma)) = 1$ with probability $1$.
2. (**Soundness**) For every $x \notin L$ and every (even unbounded) prover $P^*$, $\Pr_{\sigma}[V(x, \sigma, P^*(x, \sigma)) = 1] \le \mathrm{negl}(n)$.
3. (**Multi-theorem computational zero knowledge**) There is a PPT simulator $S$ generating a simulated CRS and proofs indistinguishable from real $(\sigma, \pi_1, \dots, \pi_m)$ for any polynomial sequence of statements $x_1, \dots, x_m \in L$.

## Depends on

- [Every NP language has a computational zero-knowledge proof](zero-knowledge-for-np/computational-zero-knowledge-for-np.md)
- [Data of a key-indexed trapdoor family](../../public-key/hardness-assumptions/family.md)

## Proof depends on

- [Data of a key-indexed trapdoor family](../../public-key/hardness-assumptions/family.md)

## Expansion

Formalize the Common Reference String (CRS) model and the hidden-bits model (HBM), where the prover sees a uniform random bit string $r$ and selectively reveals subsets of bit positions to the verifier. Prove the two-stage Feige–Lapidot–Shamir construction: (1) construct an unconditional information-theoretic NIZK proof for Graph Hamiltonicity (an $\mathsf{NP}$-complete problem) in the hidden-bits model using random permutation-matrix blocks encoded in $r$; and (2) compile any hidden-bits NIZK into a CRS-model NIZK using an enhanced trapdoor permutation $f$ with a Goldreich–Levin hard-core predicate $B$ (interpreting blocks of the CRS as $y_i = f(x_i)$ whose hidden bits are $B(x_i)$, opened by revealing $x_i$), and amplify to multi-theorem NIZK via PRGs.

## Sources

- M. Blum, P. Feldman, and S. Micali, "Non-interactive zero-knowledge and its applications", *Proceedings of the 20th Annual ACM Symposium on Theory of Computing (STOC 1988)*, 103–112.
- U. Feige, D. Lapidot, and A. Shamir, "Multiple noninteractive zero knowledge proofs under general assumptions", *SIAM Journal on Computing* 29(1) (1999), 1–28 (conference version: *FOCS 1990*, 308–317).
