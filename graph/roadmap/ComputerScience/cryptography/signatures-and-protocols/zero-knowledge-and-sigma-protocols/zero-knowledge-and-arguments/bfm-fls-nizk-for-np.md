# Blum–Feldman–Micali and Feige–Lapidot–Shamir theorem: NIZK proofs for all of NP in the CRS model

With a shared uniformly random Common Reference String (CRS), interaction is unnecessary for zero knowledge: every language in $\mathsf{NP}$ admits an adaptive, multi-theorem Non-Interactive Zero-Knowledge (NIZK) proof system.

**Theorem (Blum, Feldman, and Micali, 1988; Feige, Lapidot, and Shamir, 1999; Goldreich, 2001, §4.10; Goldreich, 2004, Appendix C.1).** Assuming the existence of a family of enhanced trapdoor permutations (Blum, Feldman, and Micali introduced NIZK under quadratic residuosity; Feige, Lapidot, and Shamir gave the general trapdoor-permutation construction, with the enhanced-TDP domain-sampling condition formalized in Goldreich, 2004, Appendix C.1), every language $L \in \mathsf{NP}$ admits a multi-theorem Non-Interactive Zero-Knowledge (NIZK) proof system $(P, V)$ in the Common Reference String model, where $P$ (given a witness) and $V$ are probabilistic polynomial-time algorithms, and given a shared uniform string $\sigma \in \{0, 1\}^{\mathrm{poly}(n)}$:

1. (**Completeness**) For every $(x, w) \in R_L$, $V(x, \sigma, P(x, w, \sigma)) = 1$ with probability $1$.
2. (**Adaptive soundness**) For every (even computationally unbounded) prover $P^*$ outputting a pair $(x, \pi)$ after seeing $\sigma$, $\Pr_{\sigma}[x \notin L \land V(x, \sigma, \pi) = 1] \le \mathrm{negl}(n)$.
3. (**Multi-theorem adaptive computational zero knowledge**) There is a PPT simulator $S$ generating a simulated CRS and proofs computationally indistinguishable from real $(\sigma, \pi_1, \dots, \pi_m)$ for any polynomial sequence of adaptively chosen statements $x_1, \dots, x_m \in L$.

## Depends on

- [Zero-knowledge interactive proofs](zero-knowledge-interactive-proofs.md)
- [Trapdoor permutations](../../../public-key/hardness-assumptions/trapdoor-permutations.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for NIZK proof systems in the Common Reference String model, enhanced trapdoor permutations (refining [trapdoor permutations](../../../public-key/hardness-assumptions/trapdoor-permutations.md) with oblivious domain sampling per Goldreich, 2004, Appendix C.1), and the hidden-bits model (HBM). Prove the two-stage Feige–Lapidot–Shamir construction: (1) construct an unconditional information-theoretic adaptive NIZK proof for Graph Hamiltonicity in the hidden-bits model using random permutation-matrix blocks encoded in the hidden bit string; and (2) compile any hidden-bits NIZK into a CRS-model NIZK using an enhanced trapdoor permutation $f$ with a Goldreich–Levin hard-core predicate $B$ (interpreting blocks of the CRS as $y_i = f(x_i)$ whose hidden bits are $B(x_i)$, opened by revealing $x_i$), and extend to multi-theorem adaptive NIZK.

## Sources

- M. Blum, P. Feldman, and S. Micali, "Non-interactive zero-knowledge and its applications", *Proceedings of the 20th Annual ACM Symposium on Theory of Computing (STOC 1988)*, 103–112.
- U. Feige, D. Lapidot, and A. Shamir, "Multiple noninteractive zero knowledge proofs under general assumptions", *SIAM Journal on Computing* 29(1) (1999), 1–28 (conference version: *FOCS 1990*, 308–317).
- O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University Press, 2001, Section 4.10.
- O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University Press, 2004, Appendix C.1.
