# Hom-triviality and CQ-triviality coincide

For triviality of a set of tuple-generating dependencies with respect to a data schema and a query schema, the homomorphism-based and conjunctive-query-based notions are equivalent.

**Lemma.** Let $T$ be a set of [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) and let $\Sigma_D$ and $\Sigma_Q$ be schemas. Then $T$ is $\Sigma_D, \Sigma_Q$-hom-trivial if and only if $T$ is $\Sigma_D, \Sigma_Q$-CQ-trivial.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)

## Proof depends on

- [Hom-conservativity implies CQ-conservativity](hom-conservativity-implies-cq-conservativity.md)
- [Characterization of CQ-conservativity via homomorphism limits](cq-conservativity-via-homomorphism-limits.md)
- [Homomorphism limits into finite instances yield homomorphisms](homomorphism-limits-into-finite-instances.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 3, Lemma 2, p. 197; also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 3.
