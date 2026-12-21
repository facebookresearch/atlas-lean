# Universality of the restricted chase for tuple-generating dependencies

The result of any fair restricted chase of an instance leaving infinitely many nulls unused, under a set of tuple-generating dependencies, maps homomorphically into every model containing the instance, so certain answers to conjunctive queries on a database are computed by evaluating the query on the chase.

**Lemma.** Let $T$ be a set of [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) and let $I$ be an instance such that $\mathbf{N} \setminus \mathrm{adom}(I)$ is infinite. For every model $J$ of $T$ with $I \subseteq J$, there exists a homomorphism $h$ from the result $\mathrm{chase}_T(I)$ of any fair restricted chase sequence for $I$ with $T$ to $J$ that is the identity on $\mathrm{adom}(I)$. Any two fair restricted chase results for $I$ with $T$ are homomorphically equivalent, and for every database $D$ and conjunctive query $q(\bar{x})$, a tuple $\bar{c} \in \mathrm{adom}(D)^{|\bar{x}|}$ belongs to $q_T(D)$ if and only if $\bar{c} \in q(\mathrm{chase}_T(D))$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)

## Proof depends on

- [Conjunctive queries are preserved under homomorphisms](../../conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-queries-are-preserved-under-homomorphisms.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 2, Lemma 1 and the surrounding paragraphs on fair chase sequences and query evaluation, p. 197; also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 2 and Appendix A.
