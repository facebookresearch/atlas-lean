# Hom-conservativity implies CQ-conservativity

Whenever the chase under one set of tuple-generating dependencies maps homomorphically over the query schema into the chase under another while fixing database constants, every conjunctive query answer over the query schema is preserved.

**Lemma.** Let $T_1$ and $T_2$ be sets of [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) and let $\Sigma_D$ and $\Sigma_Q$ be schemas. If $T_2$ is $\Sigma_D, \Sigma_Q$-hom-conservative over $T_1$, then $T_2$ is $\Sigma_D, \Sigma_Q$-CQ-conservative over $T_1$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)

## Proof depends on

- [Universality of the restricted chase for tuple-generating dependencies](universality-of-the-restricted-chase-for-tgds.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 3, paragraph following Definition 1, p. 197; also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 3.
