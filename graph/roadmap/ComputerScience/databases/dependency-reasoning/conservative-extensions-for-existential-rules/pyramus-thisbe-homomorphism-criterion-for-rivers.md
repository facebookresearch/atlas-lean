# Pyramus-Thisbe homomorphism criterion for river databases

Chasing a river database with the Pyramus-Thisbe rules admits a database-preserving query-schema homomorphism back into the river database if and only if some consecutive pair of segments mismatches in length.

**Lemma.** Let $\kappa = \langle [p_1, \dots, p_n], [t_1, \dots, t_n] \rangle$ be a pair of sequences of positive integers of the same length $n \ge 1$, and let $T_{\mathrm{myth}}$, $\Sigma_Q$ and $\mathrm{River}_\kappa$ be as in [Pyramus-Thisbe rules and river databases](pyramus-thisbe-rules-and-river-databases.md). Then there exists a database-preserving $\Sigma_Q$-homomorphism from $\mathrm{chase}_{T_{\mathrm{myth}}}(\mathrm{River}_\kappa)$ to $\mathrm{River}_\kappa$ if and only if there exists $m \in \{1, \dots, n - 1\}$ such that $t_m \ne p_{m+1}$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Pyramus-Thisbe rules and river databases](pyramus-thisbe-rules-and-river-databases.md)

## Proof depends on

- [Universality of the restricted chase for tuple-generating dependencies](universality-of-the-restricted-chase-for-tgds.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4.1, Observation 1, p. 198; also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4.1, Observation 1.
